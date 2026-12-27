import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! # Named LP leaf Q3_1.1: 36 checked witnesses. -/


/-! Fast low-memory verifier for named-branch witnesses (pure Init). -/

namespace OMA.Reid.M2.CaseCheck.Kernel

inductive KindTag where
  | typeC
  | typeQ
  deriving Repr, DecidableEq

abbrev NamedPrice := Nat × Nat × Nat × Nat

/-- Raw cleared-denominator witness exported from `draft/ancillary/*.json`. -/
structure NamedWitness where
  kind : KindTag
  special : Nat
  names : List Nat
  floors : List Nat
  scale : Nat
  weights : List Nat
  prices : List NamedPrice
  deriving Repr, DecidableEq

def heads : List Nat := [0, 1, 2, 3]
def bit (i : Nat) : Nat := 1 <<< i
def has (m i : Nat) : Bool := (m >>> i) % 2 == 1

def endCount (k : Nat) : Nat := 8 + k
def stateRadix (k : Nat) : Nat := 9 + k
def labelsOf (k : Nat) : List Nat := List.range (k + 3)
def endsOf (k : Nat) : List Nat := List.range (endCount k)

def slotVal (k s j : Nat) : Nat := s / (stateRadix k) ^ j % (stateRadix k)
def putVal (k s j d : Nat) : Nat :=
  s - slotVal k s j * (stateRadix k) ^ j + d * (stateRadix k) ^ j
def occupiedMask (k s : Nat) : Nat :=
  (labelsOf k).foldr (fun j m => if slotVal k s j == 0 then m else m + bit j) 0
def fields (k m : Nat) : List Nat := (labelsOf k).filter (has m)
def address (k s : Nat) (js : List Nat) : Nat :=
  js.foldr (fun j a => slotVal k s j - 1 + endCount k * a) 0
def groups (k : Nat) : List Nat :=
  (List.range (1 <<< (k + 3))).filter fun m => (fields k m).length ≤ 4

/-- A named end cannot be reused or be another token's occupied start. -/
def permits (m used j e : Nat) : Bool :=
  e < 8 || (!has used (e - 8) && (e == 8 + j || !has m (e - 8)))

def reserve (u e : Nat) : Nat := if e < 8 then u else u ||| bit (e - 8)

def legal (k m : Nat) : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | j :: js, u, a =>
    permits m u j (a % endCount k) &&
      legal k m js (reserve u (a % endCount k)) (a / endCount k)

def width (k : Nat) (js : List Nat) : Nat := (endCount k) ^ js.length

inductive Shape where
  | box (conditions : List Nat)
  | point (address : Nat)
  deriving Repr

abbrev Piece := Bool × Nat × Shape

def hits (k : Nat) : List Nat → Nat → Nat
  | [], _ => 1
  | c :: cs, i => if has c (i % endCount k) then hits k cs (i / endCount k) else 0

def incidence (k i : Nat) : Shape → Nat
  | .box cs => hits k cs i
  | .point a => if i == a then 1 else 0

def amount (b : Bool) (t : Piece) : Nat := if t.1 == b then t.2.1 else 0
def total (k : Nat) (b : Bool) (ts : List Piece) (i : Nat) : Nat :=
  (ts.map fun t => amount b t * incidence k i t.2.2).sum
def scalar (k : Nat) (ts : List Piece) (i : Nat) : Int :=
  (total k true ts i : Int) - total k false ts i
/-! ## Departures, cyclic words, rectangles, transfers, and witness check -/

def headArcs : KindTag → List (Nat × Nat)
  | .typeC => [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)]
  | .typeQ => [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (1, 3)]

def starArcs : List (Nat × Nat) := [(4, 0), (4, 1), (4, 2), (4, 3)]

def edgesOf (kind : KindTag) : List (Nat × Nat) := starArcs ++ headArcs kind

def other (q : NamedWitness) : List Nat := heads.filter (· != q.special)

def columns (q : NamedWitness) : List Nat :=
  (List.range 16).filter (fun c => !has c q.special) ++ q.names

def starts (q : NamedWitness) : List Nat := q.names ++ (other q).map bit

def choices (q : NamedWitness) (j : Nat) : List Nat :=
  heads.filter (has ((starts q)[j]?.getD 0))

def pairs (q : NamedWitness) : List (Nat × Nat) :=
  (labelsOf q.names.length).flatMap fun j => (choices q j).map (j, ·)

def wt (q : NamedWitness) (i : Nat) : Nat := q.weights[i]?.getD 0
def depart (q : NamedWitness) (j h : Nat) : Nat := wt q (10 + (pairs q).idxOf (j, h))

def extensions : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, xs => [] :: xs.flatMap fun h => (extensions n (xs.erase h)).map (h :: ·)

/-- Anchor at the minimum letter. Include the fused one-letter skeleton. -/
def words : List (List Nat) :=
  [0, 1, 2, 3, 4].flatMap fun h => (extensions 4 ([0, 1, 2, 3, 4].filter (h < ·))).map (h :: ·)

def links (xs : List Nat) : List (Nat × Nat) := xs.zip (xs.tail ++ xs.take 1)

def cycles (es : List (Nat × Nat)) : Nat :=
  (words.filter fun xs => xs.length ≥ 3 && (links xs).all (es.contains ·)).length

def emptyTerms (q : NamedWitness) : List Piece :=
  let es := edgesOf q.kind
  let before := cycles es
  (List.range 10).flatMap fun i =>
    let e := es[i]?.getD (0, 0)
    let after := cycles (e.swap :: es.erase e)
    let w := wt q i
    if w == 0 then [] else [(true, w * before, .box []), (false, w * after, .box [])]

def assignments (q : NamedWitness) : List Nat → List (List Nat)
  | [] => [[]]
  | j :: js => (choices q j).flatMap fun h =>
    ((assignments q js).filter fun ds => !ds.contains h).map (h :: ·)

def endMask (k : Nat) (p : Nat → Bool) : Nat :=
  (endsOf k).foldr (fun e s => if p e then s + bit e else s) 0

def wins (q : NamedWitness) (h e : Nat) : Bool := has ((columns q)[e]?.getD 0) h
def allowed (q : NamedWitness) (h : Nat) : Nat := endMask q.names.length fun e => !wins q h e

def loss (q : NamedWitness) (h e : Nat) : Nat :=
  if wins q h e then
    depart q (if e < 8 then q.names.length + (other q).idxOf h else e - 8) h
  else 0

def losses (q : NamedWitness) (h : Nat) : List (Nat × Nat) :=
  (((endsOf q.names.length).map (loss q h)).eraseDups.filter (· != 0)).map fun w =>
    (w, endMask q.names.length fun e => loss q h e == w)

def boxTerm (b : Bool) (w : Nat) (ms : List Nat) : List Piece :=
  if w == 0 || ms.contains 0 then [] else [(b, w, .box ms)]

def fromWord (q : NamedWitness) (ds : List Nat) (credit : Nat) (xs : List Nat) : List Piece :=
  if !(ds.all (xs.contains ·)) then [] else
  let es := links xs
  let edges := edgesOf q.kind
  let inside := es.filter fun e => !ds.contains e.1
  let wrong := inside.filter fun e => !edges.contains e
  let following := ds.map fun h => (es.lookup h).getD 4
  let good := following.map (allowed q)
  match wrong with
  | [] =>
    let used := (inside.map fun e => wt q (edges.idxOf e)).sum
    boxTerm true (credit + used) good ++
    (following.zipIdx.flatMap fun (h, i) =>
      (losses q h).flatMap fun (w, bad) => boxTerm false w (good.set i bad))
  | [e] => boxTerm false (wt q (edges.idxOf e.swap)) good
  | _ => []

def rectangles (q : NamedWitness) (js : List Nat) : List Piece :=
  let k := q.names.length
  if js.isEmpty then emptyTerms q else
  (assignments q js).flatMap fun ds =>
    let credit := ((js.zip ds).map fun (j, h) => depart q j h).sum
    let fixup := match js with
      | [j] => if j < k then boxTerm true credit [bit (8 + j)] else []
      | _ => []
    (words.flatMap (fromWord q ds credit)) ++ fixup

def budget (q : NamedWitness) (m j : Nat) : Nat :=
  let k := q.names.length
  if j < k then 1 else
  let h := (other q)[j - k]?.getD 4
  let f := q.floors[h]?.getD 0
  f - (q.names.filter (fun c => has c h)).length - ((fields k m).filter (· ≥ k)).length

def singletons (q : NamedWitness) (j : Nat) : List Nat :=
  let k := q.names.length
  if j < k then [8 + j] else
  (List.range 8).filter (wins q ((other q)[j - k]?.getD 4))

def priceOK (q : NamedWitness) (p : NamedPrice) : Bool :=
  let (s, j, op, _) := p
  let k := q.names.length
  let m := occupiedMask k s
  let js := fields k m
  let old := slotVal k s j
  s < (stateRadix k) ^ (k + 3) && j < k + 3 && js.length ≤ 4 &&
    legal k m js 0 (address k s js) &&
    if op == 2 then k == 3 && old ≥ 9 && old != j + 9 && !has m (old - 9)
    else old == 0 && js.length < 4 &&
      ((op == 0 && budget q m j > 0) ||
        (op == 1 && j < k && js.any fun pre => slotVal k s pre == j + 9))

def wellFormed (q : NamedWitness) : Bool :=
  q.special < 4 && (q.names.length == 2 || q.names.length == 3) &&
  q.floors.length == 4 && q.scale > 0 &&
  q.names.all (fun c => c < 16 && has c q.special) &&
  (q.names.zip q.names.tail).all (fun (a, b) => a ≤ b) &&
  let n := 10 + (pairs q).length
  q.weights.length ≥ n && (q.weights.drop n).all (· == 0) &&
  q.prices.all (priceOK q)

def debit (k m w s : Nat) : List Piece :=
  let js := fields k m
  let a := address k s js
  if legal k m js 0 a then [(false, w, .point a)] else []

def transfer (q : NamedWitness) (m : Nat) (p : NamedPrice) : List Piece :=
  let (s, j, op, w) := p
  let k := q.names.length
  let parent := occupiedMask k s
  if (op == 2 && m != parent) || (op != 2 && m != parent && m != parent + bit j) then [] else
  let credit : List Piece :=
    if m == parent then
      [(true, if op == 0 then w * budget q parent j else w, .point (address k s (fields k m)))]
    else []
  if op == 2 then
    credit ++ (endsOf k).flatMap fun e =>
      if e + 1 == slotVal k s j then [] else debit k m w (putVal k s j (e + 1))
  else if m != parent + bit j then credit else
    let app := if op == 0 then (singletons q j).flatMap fun e =>
      debit k m w (putVal k s j (e + 1)) else []
    app ++ (fields k parent).flatMap fun pre =>
      let old := slotVal k s pre
      if op == 1 && old != 9 + j then [] else
      (endsOf k).flatMap fun e => debit k m w (putVal k (putVal k s j old) pre (e + 1))

def changes (q : NamedWitness) (m : Nat) : List Piece := q.prices.flatMap (transfer q m)
def pieces (q : NamedWitness) (m : Nat) : List Piece := rectangles q (fields q.names.length m) ++ changes q m
def score (q : NamedWitness) (m i : Nat) : Int := scalar q.names.length (pieces q m) i
def coverage (k : Nat) (ms : List Nat) : Bool := ms == groups k
def LegalRow (k m i : Nat) : Prop :=
  m < 1 <<< (k + 3) ∧ (fields k m).length ≤ 4 ∧
    i < width k (fields k m) ∧ legal k m (fields k m) 0 i = true

/-! ## Fast engine: definitions

Lanes are 48 bits wide and big-endian (the first live label is the outermost digit), so every
intermediate number is only as wide as the digits it covers. The word rectangles are first summed
into a packed vector over the next-letter tuples, then expanded one digit at a time (`ev`). The
price moves are packed as one point per price times a line. -/

noncomputable section

def laneBits : Nat := 48
def bias : Nat := 2 ^ 47

def digits (n w : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldr (fun i acc => f i + (acc <<< w)) 0

/-- One digit in front of `n` further digits, on the ends in the mask `c`. -/
def spread (k n c : Nat) : Nat :=
  digits (endCount k) (laneBits * endCount k ^ n) fun e => if has c e then 1 else 0

def fullRow (k : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => digits (endCount k) (laneBits * endCount k ^ n) (fun _ => 1) * fullRow k n

/-- Packed legality indicator. -/
def geo (k m : Nat) : List Nat → Nat → Nat
  | [], _ => 1
  | j :: js, u =>
    let w := laneBits * endCount k ^ js.length
    digits 8 w (fun _ => 1) * geo k m js u +
      (digits k w (fun x => if permits m u j (x + 8) then geo k m js (u ||| bit x) else 0) <<< (w * 8))

inductive Tri where
  | mk (p n c : Nat)

def Tri.p : Tri → Nat := Tri.rec fun p _ _ => p
def Tri.n : Tri → Nat := Tri.rec fun _ n _ => n
def Tri.c : Tri → Nat := Tri.rec fun _ _ c => c

def look {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: xs, n => cond (Nat.beq n 0) x (look d xs (Nat.sub n 1))

def cut (n h x : Nat) : Nat :=
  Nat.mod (Nat.shiftRight x (Nat.mul (Nat.mul laneBits (Nat.pow 5 n)) h))
    (Nat.pow 2 (Nat.mul laneBits (Nat.pow 5 n)))

def evStep (A B : Nat) (acc r : Tri) : Tri :=
  .mk (Nat.add acc.p (Nat.mul A r.p)) (Nat.add acc.n (Nat.add (Nat.mul A r.n) (Nat.mul B r.c)))
    (Nat.add acc.c (Nat.mul A r.c))

/-- Expand the packed coefficient vectors `x` (gain), `y` (cost) and `z` (loss count). -/
def ev (A B : Nat → Nat → Nat) (n : Nat) : Nat → Nat → Nat → Tri :=
  Nat.rec (fun x y z => .mk x y z)
    (fun n ih x y z => List.rec (.mk 0 0 0) (fun h _ acc =>
      (fun x' y' z' => cond (Nat.beq (Nat.add x' (Nat.add y' z')) 0) acc
        (evStep (A n h) (B n h) acc (ih x' y' z'))) (cut n h x) (cut n h y) (cut n h z))
      [0, 1, 2, 3, 4]) n

/-- One word: the letters after heads `0..3`, whether it is good, and its two weights. -/
inductive Entry where
  | mk (a b c d t u v : Nat)

inductive Asg where
  | mk (a b c d credit used : Nat)

inductive Row where
  | mk (es : List Entry) (t u v : Nat)

def entry (q : NamedWitness) (edges : List (Nat × Nat)) (S : List Nat)
    (xl : List Nat × List (Nat × Nat)) : List Entry :=
  if !(S.all (xl.1.contains ·)) then [] else
  let inside := xl.2.filter fun e => !S.contains e.1
  let F := fun h => (xl.2.lookup h).getD 4
  match inside.filter fun e => !edges.contains e with
  | [] => [.mk (F 0) (F 1) (F 2) (F 3) 1 (inside.map fun e => wt q (edges.idxOf e)).sum 0]
  | [e] => [.mk (F 0) (F 1) (F 2) (F 3) 0 0 (wt q (edges.idxOf e.swap))]
  | _ => []

def cellSum (g : Nat → Nat → Nat → Nat) (a b c d : Nat) (es : List Entry) : Nat :=
  List.rec Nat.zero (fun e _ ih => Entry.rec (fun a' b' c' d' t u v =>
    Nat.add ih (Nat.shiftLeft (g t u v) (Nat.add (Nat.add (Nat.mul a a') (Nat.mul b b'))
      (Nat.add (Nat.mul c c') (Nat.mul d d'))))) e) es

def rowOf (es : List Entry) : Row :=
  .mk es (cellSum (fun t _ _ => t) 0 0 0 0 es) (cellSum (fun _ u _ => u) 0 0 0 0 es)
    (cellSum (fun _ _ v => v) 0 0 0 0 es)

def Asg.push (w : Nat) (x : Asg) (h g : Nat) : Asg :=
  Asg.rec (fun a b c d r u =>
    .mk (cond (Nat.beq h 0) w a) (cond (Nat.beq h 1) w b) (cond (Nat.beq h 2) w c)
      (cond (Nat.beq h 3) w d) (Nat.add g r) (Nat.lor u (bit h))) x

def Asg.used : Asg → Nat := Asg.rec fun _ _ _ _ _ u => u

def asg (C : List (List (Nat × Nat))) : List Nat → List Asg
  | [] => [.mk 0 0 0 0 0 0]
  | j :: js => let r := asg C js
    (look [] C j).flatMap fun hd =>
      r.filterMap fun x => bif has x.used hd.1 then none else
        some (x.push (laneBits * 5 ^ js.length) hd.1 hd.2)

def cellStep (a b c d r : Nat) (es : List Entry) (ih : Tri) : Tri :=
  (fun z => .mk (Nat.add (Nat.add (Nat.mul r z) (cellSum (fun _ u _ => u) a b c d es)) ih.p)
    (Nat.add (cellSum (fun _ _ v => v) a b c d es) ih.n) (Nat.add z ih.c))
    (cellSum (fun t _ _ => t) a b c d es)

def cells (E : List Row) (xs : List Asg) : Tri :=
  List.rec (.mk 0 0 0) (fun x _ ih => Asg.rec (fun a b c d r u =>
    Row.rec (fun es _ _ _ => cellStep a b c d r es ih) (look (.mk [] 0 0 0) E u)) x) xs

/-- The same sums without positions: bounds for every cell. -/
def caps (E : List Row) (xs : List Asg) : Tri :=
  List.rec (.mk 0 0 0) (fun x _ ih => Asg.rec (fun _ _ _ _ r u =>
    Row.rec (fun _ t u v => .mk (Nat.add (Nat.add (Nat.mul r t) u) ih.p) (Nat.add v ih.n) (Nat.add t ih.c))
      (look (.mk [] 0 0 0) E u)) x) xs

/-- Lane of a state on the live labels, and lane step of one label. -/
def slotLane (k s : Nat) : List Nat → Nat
  | [] => 0
  | j :: js => (slotVal k s j - 1) * endCount k ^ js.length + slotLane k s js

def pos (k : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, j => bif x == j then endCount k ^ xs.length else pos k xs j

def line (p : Nat) (es : List Nat) : Nat :=
  es.foldr (fun e acc => (1 <<< (laneBits * (e * p))) + acc) 0

/-- Prices split by the occupied mask of their state. -/
inductive Tree where
  | leaf (ps : List (Nat × NamedPrice))
  | node (l r : Tree)

def Tree.build : Nat → Nat → List (Nat × NamedPrice) → Tree
  | 0, _, ps => .leaf ps
  | n + 1, j, ps =>
    .node (build n (j + 1) (ps.filter fun p => !has p.1 j)) (build n (j + 1) (ps.filter fun p => has p.1 j))

def Tree.get : Tree → Nat → List (Nat × NamedPrice)
  | .leaf ps, _ => ps
  | .node l r, m => bif m % 2 == 0 then l.get (m / 2) else r.get (m / 2)

def Tree.at (T : Tree) (m : Nat) : List NamedPrice :=
  ((T.get m).filter fun p => p.1 == m).map (·.2)

structure Tabs where
  A : Nat → Nat → Nat
  B : Nat → Nat → Nat
  E : List Row
  C : List (List (Nat × Nat))
  T : Tree
  Z : Nat
  W : Nat

def creditPts (q : NamedWitness) (m : Nat) (js : List Nat) (ps : List NamedPrice) : Nat :=
  ps.foldr (fun p acc => ((bif p.2.2.1 == 0 then p.2.2.2 * budget q m p.2.1 else 2 * p.2.2.2)
    <<< (laneBits * slotLane q.names.length p.1 js)) + acc) 0

def loopPts (k : Nat) (js : List Nat) (ps : List NamedPrice) : Nat :=
  ps.foldr (fun p acc => bif p.2.2.1 == 0 then acc else
    (p.2.2.2 <<< (laneBits * (slotLane k p.1 js - (slotVal k p.1 p.2.1 - 1) * pos k js p.2.1))) *
      line (pos k js p.2.1) (endsOf k) + acc) 0

def singPts (k : Nat) (js : List Nat) (ps : List NamedPrice) : Nat :=
  ps.foldr (fun p acc => (p.2.2.2 <<< (laneBits * slotLane k p.1 js)) + acc) 0

def movePts (k : Nat) (js : List Nat) (j r : Nat) (ps : List NamedPrice) : Nat :=
  ps.foldr (fun p acc => (p.2.2.2 <<< (laneBits * (slotLane k p.1 js + (slotVal k p.1 r - 1) * pos k js j
    - (slotVal k p.1 r - 1) * pos k js r))) + acc) 0

def childOne (q : NamedWitness) (js : List Nat) (j : Nat) (ps : List NamedPrice) : Nat :=
  let k := q.names.length
  match ps with
  | [] => 0
  | p :: ps =>
    singPts k js (p :: ps) * line (pos k js j) (singletons q j) +
    js.foldr (fun r acc => bif r == j then acc else
      movePts k js j r (p :: ps) * line (pos k js r) (endsOf k) + acc) 0

def childPts (q : NamedWitness) (T : Tree) (m : Nat) (js : List Nat) : Nat :=
  js.foldr (fun j acc => childOne q js j ((T.at (m - bit j)).filter fun p => p.2.1 == j && p.2.2.1 == 0)
    + acc) 0

def fixSum (k : Nat) (C : List (List (Nat × Nat))) : List Nat → Nat
  | [j] => bif Nat.blt j k then ((look [] C j).map (·.2)).sum else 0
  | _ => 0

def fixPts (k : Nat) (C : List (List (Nat × Nat))) (js : List Nat) : Nat :=
  fixSum k C js <<< (laneBits * (8 + js.headD 0))

def small : Nat := 2 ^ 45

def group (q : NamedWitness) (tb : Tabs) (m : Nat) : Bool :=
  let k := q.names.length
  let js := fields k m
  let xs := asg tb.C js
  let t := cells tb.E xs
  let b := caps tb.E xs
  let r := ev tb.A tb.B js.length t.p t.n t.c
  let ps := tb.T.at m
  let test := bias * geo k m js 0
  Nat.blt (b.p + fixSum k tb.C js) small && Nat.blt b.n small && Nat.blt b.c small &&
  Nat.blt (b.c * (4 * tb.Z)) small &&
  Nat.beq ((bias * fullRow k js.length + (r.p + (creditPts q m js ps + fixPts k tb.C js)) -
    (r.n + (loopPts k js ps + childPts q tb.T m js))) &&& test) test

def mkTabs (q : NamedWitness) : Tabs :=
  let k := q.names.length
  let wl := words.map fun xs => (xs, links xs)
  let ed := edgesOf q.kind
  let al := [0, 1, 2, 3, 4].map (allowed q)
  let lo := [0, 1, 2, 3, 4].map (losses q)
  let At := [0, 1, 2, 3].map fun n => al.map (spread k n)
  let Bt := [0, 1, 2, 3].map fun n => lo.map fun l => (l.map fun x => x.1 * spread k n x.2).sum
  { A := fun n h => look 0 (look [] At n) h
    B := fun n h => look 0 (look [] Bt n) h
    E := (List.range 16).map fun S => rowOf (wl.flatMap (entry q ed (heads.filter (has S))))
    C := (labelsOf k).map fun j => (choices q j).map fun h => (h, depart q j h)
    T := Tree.build (k + 3) 0 (q.prices.map fun p => (occupiedMask k p.1, p))
    Z := (lo.map fun l => (l.map (·.1)).sum).sum
    W := (q.prices.map (·.2.2.2)).sum }

def checkFast (q : NamedWitness) (ms : List Nat) : Bool :=
  let tb := mkTabs q
  coverage q.names.length ms && wellFormed q && decide ((q.scale : Int) ≤ score q 0 0) &&
    (q.prices.all fun p => p.2.2.1 != 1) && (q.floors.all fun f => Nat.ble f 8) &&
    Nat.blt (256 * tb.W) small && (ms.drop 1).all (group q tb)

/-- Prices from one packed literal: per price a new-state bit, a retyping bit, 3 bits of label,
`b` bits of weight and, when the state is new, 22 bits of state. -/
def unpack (b : Nat) : Nat → Nat → Nat → List NamedPrice
  | 0, _, _ => []
  | n + 1, s, x =>
    let r := x >>> (b + 5)
    let s' := bif x % 2 == 1 then r % 4194304 else s
    (s', (x >>> 2) % 8, x / 2 % 2 * 2, (x >>> 5) % 2 ^ b) :: unpack b n s' (bif x % 2 == 1 then r >>> 22 else r)

/-! ## Packed digit arithmetic -/

theorem step (n w : Nat) (f : Nat → Nat) :
    digits (n + 1) w f = 2 ^ w * digits n w (fun i => f (i + 1)) + f 0 := by
  simp only [digits, List.range_succ_eq_map, List.foldr_cons, List.foldr_map,
    Nat.shiftLeft_eq, Nat.succ_eq_add_one]
  rw [Nat.add_comm, Nat.mul_comm]

theorem d_ext {n w : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    digits n w f = digits n w g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [step, step n w g,
      ih (f := fun i => f (i + 1)) (g := fun i => g (i + 1)) (fun i hi => h _ (by omega)),
      h 0 (by omega)]

theorem d_add (n w : Nat) (f g : Nat → Nat) :
    digits n w (fun i => f i + g i) = digits n w f + digits n w g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [step, step n w f, step n w g, ih (fun i => f (i + 1)) (fun i => g (i + 1)), Nat.mul_add]
    omega

theorem d_mul (n w c : Nat) (f : Nat → Nat) :
    digits n w (fun i => c * f i) = c * digits n w f := by
  induction n generalizing f with
  | zero => exact (Nat.mul_zero c).symm
  | succ n ih =>
    rw [step, step n w f, ih (fun i => f (i + 1)), Nat.mul_add, Nat.mul_left_comm (2 ^ w) c]

theorem d_zero (n w : Nat) : digits n w (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step, ih, Nat.mul_zero]

theorem d_split (a n w : Nat) (f : Nat → Nat) :
    digits (a + n) w f = 2 ^ (w * a) * digits n w (fun i => f (i + a)) + digits a w f := by
  induction a generalizing f with
  | zero => simp [digits]
  | succ a ih =>
    rw [Nat.succ_add, step, ih, step a w, Nat.mul_add, ← Nat.mul_assoc,
      Nat.mul_succ, Nat.add_comm (w * a), Nat.pow_add, Nat.add_assoc]
    simp only [Nat.add_assoc]

theorem d_bit {n w : Nat} {f : Nat → Nat} (h : ∀ i, f i < 2 ^ w)
    {i j : Nat} (hi : i < n) (hj : j < w) :
    (digits n w f).testBit (w * i + j) = (f i).testBit j := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [step, Nat.testBit_two_pow_mul_add _ (h 0)]
    cases i with
    | zero => simp [hj]
    | succ i =>
      rw [Nat.mul_succ, if_neg (by omega), show w * i + w + j - w = w * i + j by omega]
      exact ih (fun a => h (a + 1)) (by omega : i < n)

theorem d_single {n i : Nat} (w : Nat) (hi : i < n) :
    digits n w (fun j => if j = i then 1 else 0) = 2 ^ (w * i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [step]
    cases i with
    | zero => simp [d_zero]
    | succ i =>
      simp only [Nat.succ.injEq, Nat.zero_ne_add_one, ↓reduceIte, Nat.add_zero]
      rw [ih (by omega : i < n), Nat.mul_succ, Nat.pow_add, Nat.mul_comm]

theorem d_lt {n w : Nat} {f : Nat → Nat} (h : ∀ i, f i < 2 ^ w) : digits n w f < 2 ^ (w * n) := by
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    rw [step, Nat.mul_succ, Nat.add_comm (w * n), Nat.pow_add]
    have h1 := Nat.mul_le_mul_left (2 ^ w) (Nat.succ_le_of_lt (ih fun i => h (i + 1)))
    rw [Nat.mul_succ] at h1
    have := h 0
    omega

theorem d_cut {n w : Nat} {f : Nat → Nat} (h : ∀ i, f i < 2 ^ w) {i : Nat} (hi : i < n) :
    (digits n w f >>> (w * i)) % 2 ^ w = f i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < w
  · simp [hj, d_bit h hi hj]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h i) (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [hj]

/-- Big-endian packing of a function of a little-endian address. -/
def enc (R : Nat) : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n + 1, f => digits R (laneBits * R ^ n) fun e => enc R n fun i => f (e + R * i)

def lane (R : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => i % R * R ^ n + lane R n (i / R)

theorem addr_lt {R n e i : Nat} (he : e < R) (hi : i < R ^ n) : e + R * i < R ^ (n + 1) := by
  have := Nat.mul_le_mul_left R (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at this
  rw [Nat.pow_succ, Nat.mul_comm (R ^ n)]
  omega

theorem addr_split {R n i : Nat} (hi : i < R ^ (n + 1)) : i % R < R ∧ i / R < R ^ n := by
  have hR : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · subst h; simp at hi
    · exact h
  exact ⟨Nat.mod_lt _ hR, by rw [Nat.pow_succ] at hi; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)⟩

theorem addr_mod {R e : Nat} (he : e < R) (i : Nat) : (e + R * i) % R = e ∧ (e + R * i) / R = i := by
  have hR : 0 < R := by omega
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he],
    by rw [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt he, Nat.zero_add]⟩

theorem enc_ext {R n : Nat} {f g : Nat → Nat} (h : ∀ i, i < R ^ n → f i = g i) :
    enc R n f = enc R n g := by
  induction n generalizing f g with
  | zero => exact h 0 (by simp)
  | succ n ih => exact d_ext fun e he => ih fun i hi => h _ (addr_lt he hi)

theorem enc_add (R n : Nat) (f g : Nat → Nat) :
    enc R n (fun i => f i + g i) = enc R n f + enc R n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [enc, ih, d_add]

theorem enc_mul (R n c : Nat) (f : Nat → Nat) :
    enc R n (fun i => c * f i) = c * enc R n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [enc, ih, d_mul]

theorem enc_zero (R n : Nat) : enc R n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [enc, ih, d_zero]

theorem enc_lt {R n : Nat} {f : Nat → Nat} (h : ∀ i, f i < 2 ^ laneBits) :
    enc R n f < 2 ^ (laneBits * R ^ n) := by
  induction n generalizing f with
  | zero => simpa [enc] using h 0
  | succ n ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact d_lt fun e => ih fun i => h _

theorem lane_lt {R n i : Nat} (hi : i < R ^ n) : lane R n i < R ^ n := by
  induction n generalizing i with
  | zero => simp [lane]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := addr_split hi
    have := Nat.mul_le_mul_right (R ^ n) (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this
    have := ih h2
    rw [lane, Nat.pow_succ, Nat.mul_comm (R ^ n)]
    omega

theorem enc_bit {R n : Nat} {f : Nat → Nat} (h : ∀ i, f i < 2 ^ laneBits)
    {i j : Nat} (hi : i < R ^ n) (hj : j < laneBits) :
    (enc R n f).testBit (laneBits * lane R n i + j) = (f i).testBit j := by
  induction n generalizing f i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst this; simp [enc, lane]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := addr_split hi
    have hl := Nat.mul_le_mul_left laneBits (Nat.succ_le_of_lt (lane_lt h2))
    rw [Nat.mul_succ] at hl
    rw [lane, Nat.mul_add, Nat.mul_comm (i % R), ← Nat.mul_assoc, Nat.add_assoc, enc,
      d_bit (fun e => enc_lt fun i => h _) h1 (by omega), ih (fun i => h _) h2, Nat.mod_add_div]

theorem enc_cons (R n : Nat) (g f : Nat → Nat) :
    enc R (n + 1) (fun i => g (i % R) * f (i / R)) =
      digits R (laneBits * R ^ n) g * enc R n f := by
  rw [enc, Nat.mul_comm (digits _ _ g), ← d_mul]
  apply d_ext
  intro e he
  simp only [addr_mod he, enc_mul]
  exact Nat.mul_comm _ _

theorem enc_point {R n b : Nat} (hb : b < R ^ n) :
    enc R n (fun i => if i = b then 1 else 0) = 2 ^ (laneBits * lane R n b) := by
  induction n generalizing b with
  | zero =>
    have : b = 0 := by simpa using hb
    subst this; simp [enc, lane]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := addr_split hb
    have : enc R (n + 1) (fun i => if i = b then 1 else 0) =
        enc R (n + 1) (fun i => (if i % R = b % R then 1 else 0) * (if i / R = b / R then 1 else 0)) := by
      apply enc_ext
      intro i _
      by_cases hi : i = b
      · simp [hi]
      · by_cases h3 : i % R = b % R
        · by_cases h4 : i / R = b / R
          · exact absurd (by rw [← Nat.mod_add_div i R, h3, h4, Nat.mod_add_div]) hi
          · simp [hi, h4]
        · simp [hi, h3]
    rw [this, enc_cons R n (fun e => if e = b % R then 1 else 0) (fun i => if i = b / R then 1 else 0),
      ih h2, d_single _ h1, ← Nat.pow_add, lane, Nat.mul_add, Nat.mul_comm (b % R), Nat.mul_assoc]

/-- The packed comparison implies the comparison in every live lane. -/
theorem lanes_sound {R n : Nat} {p c g : Nat → Nat} (hp : ∀ i, p i < bias) (hc : ∀ i, c i ≤ bias)
    (hg : ∀ i, g i ≤ 1)
    (h : (bias * enc R n (fun _ => 1) + enc R n p - enc R n c) &&& (bias * enc R n g) = bias * enc R n g)
    {i : Nat} (hi : i < R ^ n) (h1 : g i = 1) : c i ≤ p i := by
  have e : enc R n (fun i => bias + p i - c i) + enc R n c =
      bias * enc R n (fun _ => 1) + enc R n p := by
    rw [← enc_mul, ← enc_add, ← enc_add]
    apply enc_ext
    intro i _
    have := hc i
    omega
  rw [← e, Nat.add_sub_cancel, ← enc_mul] at h
  have b1 : ∀ i, bias + p i - c i < 2 ^ laneBits := by
    intro i; have := hp i; unfold bias laneBits at *; omega
  have b2 : ∀ i, bias * g i < 2 ^ laneBits := by
    intro i
    have := Nat.mul_le_mul_left bias (hg i)
    unfold bias laneBits at *; omega
  have e := congrArg (fun v : Nat => v.testBit (laneBits * lane R n i + 47)) h
  simp only [Nat.testBit_and, enc_bit b1 hi (by decide : 47 < laneBits),
    enc_bit b2 hi (by decide : 47 < laneBits), h1, Nat.mul_one] at e
  simp only [bias, Nat.testBit_two_pow_self, Bool.and_true] at e
  have := Nat.ge_two_pow_of_testBit e
  unfold bias at *
  omega

/-! ## Expansion of the letter vectors -/

theorem spread_eq (k n c : Nat) : spread k n c =
    digits (endCount k) (laneBits * endCount k ^ n) (fun e => if has c e then 1 else 0) := rfl

theorem fullRow_eq (k n : Nat) : fullRow k n = enc (endCount k) n (fun _ => 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullRow, ih]
    exact (enc_cons (endCount k) n (fun _ => 1) (fun _ => 1)).symm

theorem has_eq (m i : Nat) : has m i = m.testBit i := by
  simp [has, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod, bne, BEq.beq]

theorem geo_eq (k m : Nat) (js : List Nat) (u : Nat) :
    geo k m js u = enc (endCount k) js.length (fun i => if legal k m js u i then 1 else 0) := by
  induction js generalizing u with
  | nil => simp [geo, enc, legal]
  | cons j js ih =>
    rw [geo, List.length_cons, enc]
    generalize hw : laneBits * endCount k ^ js.length = w
    have hE : endCount k = 8 + k := rfl
    conv => rhs; rw [hE, d_split, ← hE]
    rw [Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm _ (2 ^ (w * 8))]
    congr 1
    · congr 1
      apply d_ext
      intro x hx
      have hx' : x + 8 < endCount k := by omega
      have hr : reserve u (x + 8) = u ||| bit x := by
        rw [reserve, if_neg (by omega), Nat.add_sub_cancel]
      by_cases hp : permits m u j (x + 8) = true
      · simp only [hp, ↓reduceIte, ih, legal, addr_mod hx', Bool.true_and, hr]
      · simp only [hp, legal, addr_mod hx', Bool.false_and, Bool.false_eq_true, ↓reduceIte, enc_zero]
    · rw [Nat.mul_comm, ← d_mul]
      apply d_ext
      intro x hx
      have hx' : x < endCount k := by omega
      have hp : permits m u j x = true := by simp [permits, hx]
      simp only [Nat.mul_one, ih, legal, addr_mod hx', hp, Bool.true_and, reserve, hx, ↓reduceIte]

section Expand
variable (R : Nat) (a l : Nat → Nat → Nat)

def SA : Nat → (Nat → Nat) → Nat → Nat
  | 0, D, _ => D 0
  | n + 1, D, i => ([0, 1, 2, 3, 4].map fun h => a h (i % R) * SA n (fun c => D (h + 5 * c)) (i / R)).sum

def SB : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, _ => 0
  | n + 1, D, i => ([0, 1, 2, 3, 4].map fun h => l h (i % R) * SA R a n (fun c => D (h + 5 * c)) (i / R) +
      a h (i % R) * SB n (fun c => D (h + 5 * c)) (i / R)).sum

theorem SA_add (n : Nat) (D E : Nat → Nat) (i : Nat) :
    SA R a n (fun c => D c + E c) i = SA R a n D i + SA R a n E i := by
  induction n generalizing D E i with
  | zero => rfl
  | succ n ih =>
    simp only [SA, ih, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_add]
    omega

theorem SB_add (n : Nat) (D E : Nat → Nat) (i : Nat) :
    SB R a l n (fun c => D c + E c) i = SB R a l n D i + SB R a l n E i := by
  induction n generalizing D E i with
  | zero => rfl
  | succ n ih =>
    simp only [SB, ih, SA_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_add]
    omega

theorem SA_zero (n i : Nat) : SA R a n (fun _ => 0) i = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [SA, ih]

theorem SB_zero (n i : Nat) : SB R a l n (fun _ => 0) i = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [SB, ih, SA_zero]

/-- Product of the letter indicators, and its loss derivative. -/
def PA : List Nat → Nat → Nat
  | [], _ => 1
  | h :: f, i => a h (i % R) * PA f (i / R)

def PB : List Nat → Nat → Nat
  | [], _ => 0
  | h :: f, i => l h (i % R) * PA R a f (i / R) + a h (i % R) * PB f (i / R)

def code : List Nat → Nat
  | [] => 0
  | h :: f => h + 5 * code f

def codeLane : List Nat → Nat
  | [] => 0
  | h :: f => h * 5 ^ f.length + codeLane f

theorem code_lt {f : List Nat} (hf : ∀ h ∈ f, h < 5) : code f < 5 ^ f.length := by
  induction f with
  | nil => simp [code]
  | cons h f ih => exact addr_lt (hf h (by simp)) (ih fun x hx => hf x (by simp [hx]))

theorem codeLane_eq {f : List Nat} (hf : ∀ h ∈ f, h < 5) : lane 5 f.length (code f) = codeLane f := by
  induction f with
  | nil => rfl
  | cons h f ih =>
    have := addr_mod (hf h (by simp)) (code f)
    rw [List.length_cons, lane, code, this.1, this.2, ih fun x hx => hf x (by simp [hx]), codeLane]

theorem point_split (v h h' : Nat) (f : List Nat) (hh : h < 5) (hh' : h' < 5) :
    (fun c => if h' + 5 * c = code (h :: f) then v else 0) =
      fun c => if h' = h then (if c = code f then v else 0) else 0 := by
  funext c
  rw [code]
  by_cases e : h' = h
  · subst e
    have : h' + 5 * c = h' + 5 * code f ↔ c = code f := by omega
    simp only [this, ↓reduceIte]
  · rw [if_neg e, if_neg (by omega)]

theorem SA_point (v : Nat) {f : List Nat} (hf : ∀ h ∈ f, h < 5) (i : Nat) :
    SA R a f.length (fun c => if c = code f then v else 0) i = v * PA R a f i := by
  induction f generalizing i with
  | nil => simp [SA, code, PA]
  | cons h f ih =>
    have hh := hf h (by simp)
    have ih := ih fun x hx => hf x (by simp [hx])
    rw [List.length_cons, SA, PA]
    rw [List.map_congr_left (g := fun h' => if h' = h then v * (a h (i % R) * PA R a f (i / R)) else 0)]
    · have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
    · intro h' hm
      have hh' : h' < 5 := by simp at hm; omega
      rw [point_split v h h' f hh hh']
      by_cases e : h' = h
      · subst e; simp only [↓reduceIte, ih]; exact Nat.mul_left_comm _ _ _
      · simp only [e, ↓reduceIte, SA_zero, Nat.mul_zero]

theorem SB_point (v : Nat) {f : List Nat} (hf : ∀ h ∈ f, h < 5) (i : Nat) :
    SB R a l f.length (fun c => if c = code f then v else 0) i = v * PB R a l f i := by
  induction f generalizing i with
  | nil => simp [SB, PB]
  | cons h f ih =>
    have hh := hf h (by simp)
    have hf' : ∀ x ∈ f, x < 5 := fun x hx => hf x (by simp [hx])
    have ih := ih hf'
    rw [List.length_cons, SB, PB]
    rw [List.map_congr_left (g := fun h' => if h' = h then
      v * (l h (i % R) * PA R a f (i / R) + a h (i % R) * PB R a l f (i / R)) else 0)]
    · have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
    · intro h' hm
      have hh' : h' < 5 := by simp at hm; omega
      rw [point_split v h h' f hh hh']
      by_cases e : h' = h
      · subst e
        simp only [↓reduceIte, ih, SA_point R a v hf']
        rw [Nat.mul_add, Nat.mul_left_comm v, Nat.mul_left_comm v]
      · simp only [e, ↓reduceIte, SA_zero, SB_zero, Nat.mul_zero]

theorem PA_le (ha : ∀ h e, a h e ≤ 1) (f : List Nat) (i : Nat) : PA R a f i ≤ 1 := by
  induction f generalizing i with
  | nil => exact Nat.le_refl _
  | cons h f ih => exact Nat.mul_le_mul (ha h _) (ih _)

theorem PB_le (ha : ∀ h e, a h e ≤ 1) {Z : Nat} (hl : ∀ h, h < 5 → ∀ e, l h e ≤ Z) (f : List Nat)
    (hf : ∀ h ∈ f, h < 5) (i : Nat) : PB R a l f i ≤ f.length * Z := by
  induction f generalizing i with
  | nil => exact Nat.zero_le _
  | cons h f ih =>
    have h1 := Nat.mul_le_mul (hl h (hf h (by simp)) (i % R)) (PA_le R a ha f (i / R))
    have h2 := Nat.mul_le_mul (ha h (i % R)) (ih (fun x hx => hf x (by simp [hx])) (i / R))
    rw [PB, List.length_cons, Nat.succ_mul]
    omega

variable {R a l} {A B : Nat → Nat → Nat}

theorem cut_enc {n : Nat} {D : Nat → Nat} (hD : ∀ c, D c < 2 ^ laneBits) {h : Nat} (hh : h < 5) :
    cut n h (enc 5 (n + 1) D) = enc 5 n (fun c => D (h + 5 * c)) :=
  d_cut (fun _ => enc_lt fun _ => hD _) hh

theorem ev_zero (n : Nat) : ev A B n 0 0 0 = .mk 0 0 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have h (h : Nat) : cut n h 0 = 0 := by
      show (0 >>> _) % _ = 0
      simp
    simp only [ev, h]
    rfl

theorem ev_succ (n x y z : Nat) : ev A B (n + 1) x y z =
    [0, 1, 2, 3, 4].foldr (fun h acc =>
      evStep (A n h) (B n h) acc (ev A B n (cut n h x) (cut n h y) (cut n h z))) (.mk 0 0 0) := by
  have key (h : Nat) (acc : Tri) (x' y' z' : Nat) :
      (cond (Nat.beq (Nat.add x' (Nat.add y' z')) 0) acc (evStep (A n h) (B n h) acc (ev A B n x' y' z'))) =
        evStep (A n h) (B n h) acc (ev A B n x' y' z') := by
    cases hb : Nat.beq (Nat.add x' (Nat.add y' z')) 0
    · rfl
    · have := Nat.eq_of_beq_eq_true hb
      simp only [Nat.add_eq] at this
      obtain ⟨rfl, rfl, rfl⟩ : x' = 0 ∧ y' = 0 ∧ z' = 0 := by omega
      rw [ev_zero]
      cases acc
      simp [evStep, Tri.p, Tri.n, Tri.c]
  have gen (L : List Nat) : (List.rec (.mk 0 0 0) (fun h _ acc =>
      cond (Nat.beq (Nat.add (cut n h x) (Nat.add (cut n h y) (cut n h z))) 0) acc
        (evStep (A n h) (B n h) acc (ev A B n (cut n h x) (cut n h y) (cut n h z)))) L : Tri) =
      L.foldr (fun h acc =>
        evStep (A n h) (B n h) acc (ev A B n (cut n h x) (cut n h y) (cut n h z))) (.mk 0 0 0) := by
    induction L with
    | nil => rfl
    | cons h L ih => rw [List.foldr_cons, ← ih]; exact key h _ _ _ _
  exact gen [0, 1, 2, 3, 4]

theorem ev_eq (n : Nat)
    (hA : ∀ m, m < n → ∀ h, h < 5 → A m h = digits R (laneBits * R ^ m) (a h))
    (hB : ∀ m, m < n → ∀ h, h < 5 → B m h = digits R (laneBits * R ^ m) (l h))
    {x y z : Nat → Nat} (hx : ∀ c, x c < 2 ^ laneBits) (hy : ∀ c, y c < 2 ^ laneBits)
    (hz : ∀ c, z c < 2 ^ laneBits) :
    ev A B n (enc 5 n x) (enc 5 n y) (enc 5 n z) =
      .mk (enc R n (SA R a n x)) (enc R n (fun i => SA R a n y i + SB R a l n z i)) (enc R n (SA R a n z)) := by
  induction n generalizing x y z with
  | zero => rfl
  | succ n ih =>
    have ih := @ih (fun m hm => hA m (by omega)) (fun m hm => hB m (by omega))
    have hA := hA n (by omega)
    have hB := hB n (by omega)
    have r (h : Nat) := @ih (fun c => x (h + 5 * c)) (fun c => y (h + 5 * c)) (fun c => z (h + 5 * c))
      (fun c => hx _) (fun c => hy _) (fun c => hz _)
    have r0 := r 0
    simp only [Nat.zero_add] at r0
    rw [ev_succ]
    simp only [List.foldr_cons, List.foldr_nil, cut_enc hx, cut_enc hy, cut_enc hz, r, r0,
      show (0:Nat) < 5 by decide, show (1:Nat) < 5 by decide, show (2:Nat) < 5 by decide,
      show (3:Nat) < 5 by decide, show (4:Nat) < 5 by decide, hA, hB, evStep, Tri.p, Tri.n, Tri.c,
      ← enc_cons, Nat.add_eq, Nat.mul_eq, ← enc_add, Nat.zero_add]
    congr 1 <;> apply enc_ext <;> intro i _ <;>
      simp only [SA, SB, Nat.zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_add] <;> omega

end Expand

/-! ## Word rectangles as letter vectors -/

theorem sum_mul {α : Type} (c : Nat) (f : α → Nat) (xs : List α) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_mul_right {α : Type} (c : Nat) (f : α → Nat) (xs : List α) :
    (xs.map fun x => f x * c).sum = (xs.map f).sum * c := by
  simp only [Nat.mul_comm _ c, sum_mul]

theorem sum_add {α : Type} (f g : α → Nat) (xs : List α) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_zero {α : Type} (xs : List α) : (xs.map fun _ => 0).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]

theorem sum_ext {α : Type} {f g : α → Nat} {xs : List α} (h : ∀ x ∈ xs, f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by rw [List.map_congr_left h]

theorem total_append (k : Nat) (b : Bool) (xs ys : List Piece) (i : Nat) :
    total k b (xs ++ ys) i = total k b xs i + total k b ys i := by
  simp only [total, List.map_append, List.sum_append]

theorem total_flatMap {α : Type} (k : Nat) (b : Bool) (f : α → List Piece) (xs : List α) (i : Nat) :
    total k b (xs.flatMap f) i = (xs.map fun x => total k b (f x) i).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, total_append, ih, List.map_cons, List.sum_cons]

theorem total_nil (k : Nat) (b : Bool) (i : Nat) : total k b [] i = 0 := rfl

theorem has_zero (e : Nat) : has 0 e = false := by simp [has]

theorem hits_zero {k : Nat} {ms : List Nat} (h : 0 ∈ ms) (i : Nat) : hits k ms i = 0 := by
  induction ms generalizing i with
  | nil => cases h
  | cons c cs ih =>
    rw [hits]
    rcases List.mem_cons.mp h with rfl | h
    · simp [has_zero]
    · simp [ih h]

theorem total_box (k : Nat) (b b' : Bool) (w : Nat) (ms : List Nat) (i : Nat) :
    total k b (boxTerm b' w ms) i = if b' = b then w * hits k ms i else 0 := by
  unfold boxTerm
  by_cases hw : w = 0
  · simp [hw, total]
  · by_cases hm : 0 ∈ ms
    · simp [hm, total, hits_zero hm]
    · by_cases hb : b' = b <;> simp [hw, hm, total, amount, incidence, hb]

def letA (q : NamedWitness) (h e : Nat) : Nat := if has (allowed q h) e then 1 else 0
def letL (q : NamedWitness) (h e : Nat) : Nat :=
  ((losses q h).map fun x => x.1 * (if has x.2 e then 1 else 0)).sum

abbrev WA (q : NamedWitness) := PA (endCount q.names.length) (letA q)
abbrev WB (q : NamedWitness) := PB (endCount q.names.length) (letA q) (letL q)

theorem hits_cons (k c : Nat) (cs : List Nat) (i : Nat) :
    hits k (c :: cs) i = (if has c (i % endCount k) then 1 else 0) * hits k cs (i / endCount k) := by
  rw [hits]; split <;> simp

theorem hits_allowed (q : NamedWitness) (f : List Nat) (i : Nat) :
    hits q.names.length (f.map (allowed q)) i = WA q f i := by
  induction f generalizing i with
  | nil => rfl
  | cons h f ih => rw [List.map_cons, hits_cons, ih]; rfl

theorem hits_losses (q : NamedWitness) (f : List Nat) (i : Nat) :
    (f.zipIdx.map fun x => ((losses q x.1).map fun y =>
      y.1 * hits q.names.length ((f.map (allowed q)).set x.2 y.2) i).sum).sum = WB q f i := by
  induction f generalizing i with
  | nil => rfl
  | cons h f ih =>
    rw [List.zipIdx_cons, List.zipIdx_succ]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, List.set_cons_zero,
      List.set_cons_succ, hits_cons, hits_allowed, ← Nat.mul_assoc, sum_mul_right]
    simp only [Nat.mul_assoc, Nat.mul_left_comm _ (if has (allowed q h) _ then 1 else 0), sum_mul, ih]
    rfl

def pickL (a b c d h : Nat) : Nat := cond (h == 0) a (cond (h == 1) b (cond (h == 2) c d))

theorem pickL_eq (F : Nat → Nat) {h : Nat} (hh : h < 4) : pickL (F 0) (F 1) (F 2) (F 3) h = F h := by
  have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

def Entry.f : Entry → Nat → Nat := Entry.rec fun a b c d _ _ _ => pickL a b c d
def Entry.app (g : Nat → Nat → Nat → Nat) : Entry → Nat := Entry.rec fun _ _ _ _ t u v => g t u v

def gT (r t u _ : Nat) : Nat := r * t + u
def gV (_ _ v : Nat) : Nat := v
def gC (t _ _ : Nat) : Nat := t

theorem contains_congr {S ds : List Nat} (h : ∀ x, x ∈ S ↔ x ∈ ds) (x : Nat) :
    S.contains x = ds.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact h x

theorem fromWord_total (q : NamedWitness) {S ds : List Nat} (hS : ∀ x, x ∈ S ↔ x ∈ ds)
    (hd : ∀ h ∈ ds, h < 4) (r : Nat) (xs : List Nat) (i : Nat) :
    total q.names.length true (fromWord q ds r xs) i =
      ((entry q (edgesOf q.kind) S (xs, links xs)).map fun e => e.app (gT r) * WA q (ds.map e.f) i).sum ∧
    total q.names.length false (fromWord q ds r xs) i =
      ((entry q (edgesOf q.kind) S (xs, links xs)).map fun e =>
        e.app gV * WA q (ds.map e.f) i + e.app gC * WB q (ds.map e.f) i).sum := by
  have hall : (S.all (xs.contains ·)) = ds.all (xs.contains ·) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun h x hx => h x ((hS x).mpr hx), fun h x hx => h x ((hS x).mp hx)⟩
  have hF (F : Nat → Nat) : ds.map (pickL (F 0) (F 1) (F 2) (F 3)) = ds.map F :=
    List.map_congr_left fun h hh => pickL_eq F (hd h hh)
  unfold fromWord entry
  simp only [hall, contains_congr hS]
  cases ds.all (xs.contains ·)
  · exact ⟨rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    generalize hin : (links xs).filter (fun e => !ds.contains e.1) = inside
    generalize inside.filter (fun e => !(edgesOf q.kind).contains e) = wrong
    have hb := hits_losses q (ds.map fun h => ((links xs).lookup h).getD 4) i
    match wrong with
    | [] =>
      simp only [total_append, total_flatMap, total_box, hits_allowed, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Entry.app, Entry.f, hF (fun h => ((links xs).lookup h).getD 4),
        gT, gV, gC]
      refine ⟨?_, ?_⟩
      · simp [sum_zero]
      · simpa using hb
    | [e] =>
      simp only [total_box, hits_allowed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Entry.app, Entry.f, hF (fun h => ((links xs).lookup h).getD 4), gT, gV, gC]
      simp
    | _ :: _ :: _ => exact ⟨rfl, rfl⟩

section Rep
variable (R : Nat) (a l : Nat → Nat → Nat) (Z : Nat)

/-- `X` packs a letter vector with cells at most `T` and the given expansions. -/
def Rep (n X T : Nat) (S S' : Nat → Nat) : Prop :=
  ∃ D, X = enc 5 n D ∧ (∀ c, D c ≤ T) ∧ (∀ i, SA R a n D i = S i) ∧ (∀ i, SB R a l n D i = S' i) ∧
    (∀ i, S i ≤ T) ∧ (∀ i, S' i ≤ T * (n * Z))

theorem Rep.zero (n : Nat) : Rep R a l Z n 0 0 (fun _ => 0) (fun _ => 0) :=
  ⟨fun _ => 0, (enc_zero 5 n).symm, fun _ => Nat.le_refl _, SA_zero R a n, SB_zero R a l n,
    fun _ => Nat.le_refl _, fun _ => Nat.zero_le _⟩

variable {R a l Z}

theorem Rep.add {n X T Y U : Nat} {S S' P P' : Nat → Nat} (h : Rep R a l Z n X T S S')
    (g : Rep R a l Z n Y U P P') :
    Rep R a l Z n (X + Y) (T + U) (fun i => S i + P i) (fun i => S' i + P' i) := by
  obtain ⟨D, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨E, g1, g2, g3, g4, g5, g6⟩ := g
  exact ⟨fun c => D c + E c, by rw [h1, g1, enc_add], fun c => Nat.add_le_add (h2 c) (g2 c),
    fun i => by rw [SA_add, h3, g3], fun i => by rw [SB_add, h4, g4],
    fun i => Nat.add_le_add (h5 i) (g5 i),
    fun i => by rw [Nat.add_mul]; exact Nat.add_le_add (h6 i) (g6 i)⟩

theorem Rep.point (ha : ∀ h e, a h e ≤ 1) (hl : ∀ h, h < 5 → ∀ e, l h e ≤ Z) (v : Nat) {f : List Nat}
    (hf : ∀ h ∈ f, h < 5) :
    Rep R a l Z f.length (v <<< (laneBits * codeLane f)) v (fun i => v * PA R a f i)
      (fun i => v * PB R a l f i) := by
  refine ⟨fun c => if c = code f then v else 0, ?_, fun c => by dsimp only; split <;> omega,
    SA_point R a v hf, SB_point R a l v hf, fun i => ?_,
    fun i => Nat.mul_le_mul_left v (PB_le R a l ha hl f hf i)⟩
  · rw [Nat.shiftLeft_eq, ← codeLane_eq hf, ← enc_point (code_lt hf), ← enc_mul]
    apply enc_ext; intro c _; split <;> simp
  · simpa using Nat.mul_le_mul_left v (PA_le R a ha f i)

theorem cellSum_nil (g : Nat → Nat → Nat → Nat) (a b c d : Nat) : cellSum g a b c d [] = 0 := rfl

theorem cellSum_cons (g : Nat → Nat → Nat → Nat) (a b c d : Nat) (e : Entry) (es : List Entry) :
    cellSum g a b c d (e :: es) = cellSum g a b c d es +
      e.app g <<< (a * e.f 0 + b * e.f 1 + (c * e.f 2 + d * e.f 3)) := by
  cases e; rfl

theorem cellSum_lin (r a b c d : Nat) (es : List Entry) :
    r * cellSum gC a b c d es + cellSum (fun _ u _ => u) a b c d es = cellSum (gT r) a b c d es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have : e.app (gT r) = r * e.app gC + e.app (fun _ u _ => u) := by cases e; rfl
    simp only [cellSum_cons, ← ih, this, Nat.shiftLeft_eq, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
    omega

theorem cellSum_rep (ha : ∀ h e, a h e ≤ 1) (hl : ∀ h, h < 5 → ∀ e, l h e ≤ Z) (g : Nat → Nat → Nat → Nat)
    {ds : List Nat} {w x y z : Nat} (es : List Entry)
    (hdot : ∀ F : Nat → Nat, w * F 0 + x * F 1 + (y * F 2 + z * F 3) = laneBits * codeLane (ds.map F))
    (hes : ∀ e ∈ es, ∀ h, e.f h < 5) :
    Rep R a l Z ds.length (cellSum g w x y z es) (cellSum g 0 0 0 0 es)
      (fun i => (es.map fun e => e.app g * PA R a (ds.map e.f) i).sum)
      (fun i => (es.map fun e => e.app g * PB R a l (ds.map e.f) i).sum) := by
  induction es with
  | nil => exact Rep.zero R a l Z _
  | cons e es ih =>
    have h1 := ih fun e he => hes e (by simp [he])
    have h2 := Rep.point (R := R) ha hl (e.app g) (f := ds.map e.f) (by
      intro h hh
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hh
      exact hes e (by simp) x)
    rw [List.length_map] at h2
    have h3 := h1.add h2
    rw [cellSum_cons, cellSum_cons, hdot]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.shiftLeft_zero, List.map_cons, List.sum_cons]
    simpa only [Nat.add_comm] using h3

end Rep

def Asg.at : Asg → Nat → Nat := Asg.rec fun a b c d _ _ => pickL a b c d
def Asg.r : Asg → Nat := Asg.rec fun _ _ _ _ r _ => r

theorem sum_flatMap {α β : Type} (f : α → List β) (g : β → Nat) (xs : List α) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, ih]

theorem look_eq {α : Type} (d : α) (xs : List α) (i : Nat) : look d xs i = xs[i]?.getD d := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (by simp)

section Cells
variable {R : Nat} {a l : Nat → Nat → Nat} {Z : Nat}

theorem cells_rep (ha : ∀ h e, a h e ≤ 1) (hl : ∀ h, h < 5 → ∀ e, l h e ≤ Z) {E : List Row} {n : Nat}
    (A : List Nat → Asg) (es : List Nat → List Entry) (dss : List (List Nat))
    (h : ∀ ds ∈ dss, ds.length = n ∧ look (.mk [] 0 0 0) E (A ds).used = rowOf (es ds) ∧
      (∀ F : Nat → Nat, (A ds).at 0 * F 0 + (A ds).at 1 * F 1 + ((A ds).at 2 * F 2 + (A ds).at 3 * F 3) =
        laneBits * codeLane (ds.map F)) ∧ ∀ e ∈ es ds, ∀ h, e.f h < 5) :
    Rep R a l Z n (cells E (dss.map A)).p (caps E (dss.map A)).p
      (fun i => (dss.map fun ds => ((es ds).map fun e => e.app (gT (A ds).r) * PA R a (ds.map e.f) i).sum).sum)
      (fun i => (dss.map fun ds => ((es ds).map fun e => e.app (gT (A ds).r) * PB R a l (ds.map e.f) i).sum).sum) ∧
    Rep R a l Z n (cells E (dss.map A)).n (caps E (dss.map A)).n
      (fun i => (dss.map fun ds => ((es ds).map fun e => e.app gV * PA R a (ds.map e.f) i).sum).sum)
      (fun i => (dss.map fun ds => ((es ds).map fun e => e.app gV * PB R a l (ds.map e.f) i).sum).sum) ∧
    Rep R a l Z n (cells E (dss.map A)).c (caps E (dss.map A)).c
      (fun i => (dss.map fun ds => ((es ds).map fun e => e.app gC * PA R a (ds.map e.f) i).sum).sum)
      (fun i => (dss.map fun ds => ((es ds).map fun e => e.app gC * PB R a l (ds.map e.f) i).sum).sum) := by
  induction dss with
  | nil => exact ⟨Rep.zero R a l Z n, Rep.zero R a l Z n, Rep.zero R a l Z n⟩
  | cons ds dss ih =>
    obtain ⟨i1, i2, i3⟩ := ih fun x hx => h x (by simp [hx])
    obtain ⟨h1, h2, h3, h4⟩ := h ds (by simp)
    subst h1
    generalize hx : A ds = x at h2 h3
    have rp (g) := cellSum_rep (R := R) ha hl g (es ds) h3 h4
    cases x with
    | mk w0 w1 w2 w3 r u =>
      have e1 : cells E ((ds :: dss).map A) = cellStep w0 w1 w2 w3 r (es ds) (cells E (dss.map A)) := by
        rw [List.map_cons, hx]
        show (Row.rec (fun es _ _ _ => cellStep w0 w1 w2 w3 r es (cells E (dss.map A)))
          (look (.mk [] 0 0 0) E u) : Tri) = _
        rw [show look (.mk [] 0 0 0) E u = rowOf (es ds) from h2]
        rfl
      have e2 : caps E ((ds :: dss).map A) =
          .mk (r * cellSum gC 0 0 0 0 (es ds) + cellSum (fun _ u _ => u) 0 0 0 0 (es ds) + (caps E (dss.map A)).p)
            (cellSum gV 0 0 0 0 (es ds) + (caps E (dss.map A)).n)
            (cellSum gC 0 0 0 0 (es ds) + (caps E (dss.map A)).c) := by
        rw [List.map_cons, hx]
        show (Row.rec (fun _ t u v => .mk (r * t + u + (caps E (dss.map A)).p) (v + (caps E (dss.map A)).n)
          (t + (caps E (dss.map A)).c)) (look (.mk [] 0 0 0) E u) : Tri) = _
        rw [show look (.mk [] 0 0 0) E u = rowOf (es ds) from h2]
        rfl
      rw [e1, e2, cellSum_lin]
      simp only [List.map_cons, List.sum_cons, hx]
      refine ⟨?_, (rp gV).add i2, (rp gC).add i3⟩
      show Rep R a l Z ds.length (r * cellSum gC w0 w1 w2 w3 (es ds) +
        cellSum (fun _ u _ => u) w0 w1 w2 w3 (es ds) + _) _ _ _
      rw [cellSum_lin]
      exact (rp (gT r)).add i1

end Cells

/-- The packed record of one assignment of heads to live labels. -/
def asgOf (q : NamedWitness) : List Nat → List Nat → Asg
  | j :: js, h :: ds => (asgOf q js ds).push (laneBits * 5 ^ js.length) h (depart q j h)
  | _, _ => .mk 0 0 0 0 0 0

theorem has_or (u h x : Nat) : has (u ||| bit h) x = (has u x || h == x) := by
  rw [has_eq, has_eq, Nat.testBit_or, bit, Nat.one_shiftLeft, Nat.testBit_two_pow]
  rfl

theorem push_used (w : Nat) (x : Asg) (h g : Nat) : (x.push w h g).used = x.used ||| bit h := by
  cases x; rfl

theorem push_r (w : Nat) (x : Asg) (h g : Nat) : (x.push w h g).r = g + x.r := by
  cases x; rfl

theorem asgOf_spec (q : NamedWitness) (js ds : List Nat) (hlen : ds.length = js.length)
    (hd : ∀ h ∈ ds, h < 4) (hn : ds.Nodup) :
    (∀ h, has (asgOf q js ds).used h = ds.contains h) ∧ (asgOf q js ds).used < 16 ∧
    (asgOf q js ds).r = ((js.zip ds).map fun x => depart q x.1 x.2).sum ∧
    (∀ h, h < 4 → h ∉ ds → (asgOf q js ds).at h = 0) ∧
    ∀ F : Nat → Nat, (asgOf q js ds).at 0 * F 0 + (asgOf q js ds).at 1 * F 1 +
      ((asgOf q js ds).at 2 * F 2 + (asgOf q js ds).at 3 * F 3) = laneBits * codeLane (ds.map F) := by
  induction js generalizing ds with
  | nil =>
    cases ds with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨fun h => has_zero h, show 0 < 16 by decide, rfl, ?_, fun F => ?_⟩
      · intro h hh _
        have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      · simp [asgOf, Asg.at, pickL, codeLane]
  | cons j js ih =>
    cases ds with
    | nil => simp at hlen
    | cons h ds =>
      obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
      have hlen' : ds.length = js.length := by simpa using hlen
      obtain ⟨u1, u2, u3, u4, u5⟩ := ih ds hlen' (fun x hx => hd x (by simp [hx])) hn2
      have hh := hd h (by simp)
      have h4 : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
      have h0 := u4 h hh hn1
      rw [asgOf]
      refine ⟨fun x => ?_, ?_, ?_, ?_, fun F => ?_⟩
      · rw [push_used, has_or, u1, List.contains_cons, Bool.or_comm]
        congr 1
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
      · rw [push_used]
        refine Nat.or_lt_two_pow (n := 4) u2 ?_
        rcases h4 with rfl | rfl | rfl | rfl <;> decide
      · rw [push_r, u3]; rfl
      · intro x hx hx'
        have hne : x ≠ h := fun e => hx' (by simp [e])
        have hz := u4 x hx fun e => hx' (by simp [e])
        have x4 : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
        generalize asgOf q js ds = y at hz
        cases y
        rcases h4 with rfl | rfl | rfl | rfl <;> rcases x4 with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hne | exact hz
      · have hF := u5 F
        rw [List.map_cons, codeLane, List.length_map, Nat.mul_add, ← hF, hlen',
          Nat.mul_comm (F h), ← Nat.mul_assoc]
        generalize asgOf q js ds = y at h0
        generalize laneBits * 5 ^ js.length = w
        cases y
        rcases h4 with rfl | rfl | rfl | rfl <;>
          simp only [Asg.push, Asg.at, pickL, Nat.beq] at h0 ⊢ <;> simp at h0 ⊢ <;> subst h0 <;> omega

theorem assignments_spec (q : NamedWitness) (js : List Nat) :
    ∀ ds ∈ assignments q js, ds.length = js.length ∧ (∀ h ∈ ds, h < 4) ∧ ds.Nodup := by
  induction js with
  | nil => intro ds h; simp [assignments] at h; subst h; simp
  | cons j js ih =>
    intro ds h
    simp only [assignments, List.mem_flatMap, List.mem_map, List.mem_filter] at h
    obtain ⟨h, hh, ds, ⟨hm, hc⟩, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih ds hm
    have h4 : h < 4 := by
      have := (List.mem_filter.mp hh).1
      simp [heads] at this; omega
    refine ⟨by simp [h1], fun x hx => ?_, List.nodup_cons.mpr ⟨?_, h3⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h4
      · exact h2 x hx
    · simpa using hc

theorem asg_eq (q : NamedWitness) {C : List (List (Nat × Nat))} (js : List Nat)
    (hC : ∀ j ∈ js, look [] C j = (choices q j).map fun h => (h, depart q j h)) :
    asg C js = (assignments q js).map (asgOf q js) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have ih := ih fun x hx => hC x (by simp [hx])
    have key (h : Nat) (L : List (List Nat)) (hL : ∀ ds ∈ L, has (asgOf q js ds).used h = ds.contains h) :
        ((L.map (asgOf q js)).filterMap fun x => bif has x.used h then none else
          some (x.push (laneBits * 5 ^ js.length) h (depart q j h))) =
        ((L.filter fun ds => !ds.contains h).map (h :: ·)).map (asgOf q (j :: js)) := by
      induction L with
      | nil => rfl
      | cons ds L ihL =>
        have h1 := hL ds (by simp)
        have h2 := ihL fun x hx => hL x (by simp [hx])
        rw [List.map_cons, List.filterMap_cons, h1, h2, List.filter_cons]
        cases ds.contains h <;> rfl
    rw [asg, assignments, hC j (by simp), ih, List.flatMap_map, List.map_flatMap]
    congr 1
    funext h
    refine key h _ fun ds hds => ?_
    obtain ⟨h1, h2, h3⟩ := assignments_spec q js ds hds
    exact (asgOf_spec q js ds h1 h2 h3).1 h

/-- Word entries for a set of departing heads. -/
def esOf (q : NamedWitness) (u : Nat) : List Entry :=
  (words.map fun xs => (xs, links xs)).flatMap (entry q (edgesOf q.kind) (heads.filter (has u)))

theorem words_next : ∀ xs ∈ words, ∀ h ∈ heads, ((links xs).lookup h).getD 4 < 5 := by decide +kernel

theorem esOf_lt (q : NamedWitness) (u : Nat) : ∀ e ∈ esOf q u, ∀ h, e.f h < 5 := by
  intro e he h
  simp only [esOf, List.mem_flatMap, List.mem_map] at he
  obtain ⟨_, ⟨xs, hx, rfl⟩, he⟩ := he
  have hw := words_next xs hx
  have w0 := hw 0 (by decide)
  have w1 := hw 1 (by decide)
  have w2 := hw 2 (by decide)
  have w3 := hw 3 (by decide)
  have fin (a b c d : Nat) (ha : a < 5) (hb : b < 5) (hc : c < 5) (hd : d < 5) : pickL a b c d h < 5 := by
    unfold pickL
    cases h == 0 <;> cases h == 1 <;> cases h == 2 <;> assumption
  unfold entry at he
  split at he
  · cases he
  · dsimp only at he
    split at he
    · rw [List.mem_singleton.mp he]; exact fin _ _ _ _ w0 w1 w2 w3
    · rw [List.mem_singleton.mp he]; exact fin _ _ _ _ w0 w1 w2 w3
    · cases he

def fixAt (k : Nat) : List Nat → Nat → Nat
  | [j], i => if j < k ∧ i = 8 + j then 1 else 0
  | _, _ => 0

theorem has_bit (h x : Nat) : has (bit h) x = (h == x) := by
  have := has_or 0 h x
  rwa [Nat.zero_or, has_zero, Bool.false_or] at this

theorem rect_total (q : NamedWitness) {C : List (List (Nat × Nat))} (js : List Nat) (hne : js ≠ [])
    (hC : ∀ x ∈ js, look [] C x = (choices q x).map fun h => (h, depart q x h))
    (i : Nat) (hi : i < endCount q.names.length ^ js.length) :
    total q.names.length true (rectangles q js) i =
      ((assignments q js).map fun ds => ((esOf q (asgOf q js ds).used).map fun e =>
        e.app (gT (asgOf q js ds).r) * WA q (ds.map e.f) i).sum).sum +
      fixSum q.names.length C js * fixAt q.names.length js i ∧
    total q.names.length false (rectangles q js) i =
      ((assignments q js).map fun ds => ((esOf q (asgOf q js ds).used).map fun e =>
        e.app gV * WA q (ds.map e.f) i + e.app gC * WB q (ds.map e.f) i).sum).sum := by
  obtain ⟨j, js, rfl⟩ := List.exists_cons_of_ne_nil hne
  have word (ds : List Nat) (hds : ds ∈ assignments q (j :: js)) (r : Nat)
      (hr : r = (((j :: js).zip ds).map fun x => depart q x.1 x.2).sum) :
      total q.names.length true (words.flatMap (fromWord q ds r)) i =
        ((esOf q (asgOf q (j :: js) ds).used).map fun e =>
          e.app (gT (asgOf q (j :: js) ds).r) * WA q (ds.map e.f) i).sum ∧
      total q.names.length false (words.flatMap (fromWord q ds r)) i =
        ((esOf q (asgOf q (j :: js) ds).used).map fun e =>
          e.app gV * WA q (ds.map e.f) i + e.app gC * WB q (ds.map e.f) i).sum := by
    obtain ⟨h1, h2, h3⟩ := assignments_spec q _ ds hds
    obtain ⟨u1, _, u3, _⟩ := asgOf_spec q _ ds h1 h2 h3
    have hS : ∀ x, x ∈ heads.filter (has (asgOf q (j :: js) ds).used) ↔ x ∈ ds := by
      intro x
      rw [List.mem_filter, u1, List.contains_iff_mem]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      have := h2 x h
      simp [heads]; omega
    rw [u3, ← hr, esOf, sum_flatMap, sum_flatMap, total_flatMap, total_flatMap, List.map_map, List.map_map]
    exact ⟨sum_ext fun xs _ => (fromWord_total q hS h2 r xs i).1,
      sum_ext fun xs _ => (fromWord_total q hS h2 r xs i).2⟩
  have fixT : ((assignments q (j :: js)).map fun ds => total q.names.length true
      (match j :: js with
        | [j] => if j < q.names.length then boxTerm true
            (((j :: js).zip ds).map fun x => depart q x.1 x.2).sum [bit (8 + j)] else []
        | _ => []) i).sum = fixSum q.names.length C (j :: js) * fixAt q.names.length (j :: js) i := by
    cases js with
    | cons _ _ => simp only [total_nil, sum_zero, fixSum, Nat.zero_mul]
    | nil =>
      have hj : assignments q [j] = (choices q j).map fun h => [h] := by
        simp [assignments]
        induction choices q j with
        | nil => rfl
        | cons x xs ih => simp [List.flatMap_cons, ih]
      have hmod : i % endCount q.names.length = i := Nat.mod_eq_of_lt (by simpa using hi)
      simp only [hj, List.map_map, Function.comp_def, fixSum, fixAt, hC j (by simp)]
      by_cases hk : j < q.names.length
      · have hk' : Nat.blt j q.names.length = true := by simpa [Nat.blt_eq] using hk
        simp only [hk, hk', ↓reduceIte, cond_true, total_box, hits, hmod, has_bit, beq_iff_eq,
          true_and, sum_mul_right, List.zip_cons_cons, List.zip_nil_right, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, eq_comm (a := i)]
      · have hk' : Nat.blt j q.names.length = false := by
          rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact hk
        simp only [hk, hk', ↓reduceIte, cond_false, total_nil, sum_zero, Nat.zero_mul]
  have fixF : ((assignments q (j :: js)).map fun ds => total q.names.length false
      (match j :: js with
        | [j] => if j < q.names.length then boxTerm true
            (((j :: js).zip ds).map fun x => depart q x.1 x.2).sum [bit (8 + j)] else []
        | _ => []) i).sum = 0 := by
    cases js with
    | cons _ _ => simp only [total_nil, sum_zero]
    | nil =>
      by_cases hk : j < q.names.length <;>
        simp only [hk, ↓reduceIte, total_box, total_nil, sum_zero, Bool.true_eq_false]
  constructor
  · rw [← fixT, ← sum_add]
    rw [rectangles]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    refine (total_flatMap _ _ _ _ _).trans (sum_ext fun ds hds => ?_)
    rw [total_append]; rw [(word ds hds _ rfl).1]; cases js <;> rfl
  · rw [← Nat.add_zero (List.sum _), ← fixF, ← sum_add]
    rw [rectangles]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    refine (total_flatMap _ _ _ _ _).trans (sum_ext fun ds hds => ?_)
    rw [total_append]; rw [(word ds hds _ rfl).2]; cases js <;> rfl

/-! ## Price moves as packed lines -/

theorem slotVal_lt (k s j : Nat) : slotVal k s j < stateRadix k :=
  Nat.mod_lt _ (by unfold stateRadix; omega)

theorem slotVal_succ (k s j : Nat) : slotVal k s (j + 1) = slotVal k (s / stateRadix k) j := by
  unfold slotVal; rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem slotVal_mul_le (k s j : Nat) : slotVal k s j * stateRadix k ^ j ≤ s :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) (Nat.div_mul_le_self _ _)

theorem putVal_self (k s j : Nat) : putVal k s j (slotVal k s j) = s :=
  Nat.sub_add_cancel (slotVal_mul_le k s j)

theorem slotVal_put (k s j d x : Nat) (hd : d < stateRadix k) :
    slotVal k (putVal k s j d) x = if x = j then d else slotVal k s x := by
  have hr : 0 < stateRadix k := by omega
  have split (q r : Nat) (h : r < stateRadix k) :
      (stateRadix k * q + r) / stateRadix k = q ∧ (stateRadix k * q + r) % stateRadix k = r := by
    rw [Nat.add_comm]; exact ⟨(addr_mod h q).2, (addr_mod h q).1⟩
  have zero (s : Nat) : slotVal k s 0 = s % stateRadix k := by simp [slotVal]
  have hs := Nat.div_add_mod s (stateRadix k)
  have hm := Nat.mod_lt s hr
  induction j generalizing s x with
  | zero =>
    have e : putVal k s 0 d = stateRadix k * (s / stateRadix k) + d := by
      rw [putVal, zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one]; omega
    obtain ⟨h1, h2⟩ := split (s / stateRadix k) d hd
    rw [e]
    cases x with
    | zero => rw [zero, h2, if_pos rfl]
    | succ x => rw [slotVal_succ, h1, slotVal_succ, if_neg (by omega)]
  | succ j ih =>
    have hle := slotVal_mul_le k (s / stateRadix k) j
    have e : putVal k s (j + 1) d =
        stateRadix k * putVal k (s / stateRadix k) j d + s % stateRadix k := by
      rw [putVal, putVal, slotVal_succ, Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_add,
        Nat.mul_sub, Nat.mul_comm _ (stateRadix k), Nat.mul_comm (d * _) (stateRadix k)]
      have := Nat.mul_le_mul_left (stateRadix k) hle
      omega
    obtain ⟨h1, h2⟩ := split (putVal k (s / stateRadix k) j d) _ hm
    rw [e]
    cases x with
    | zero => rw [zero, h2, zero, if_neg (by omega)]
    | succ x =>
      rw [slotVal_succ, h1, slotVal_succ, ih _ _ (Nat.div_add_mod _ _) (Nat.mod_lt _ hr)]
      simp only [Nat.succ.injEq]

theorem slot_digit (k s j : Nat) : slotVal k s j - 1 < endCount k := by
  have := slotVal_lt k s j
  unfold stateRadix endCount at *; omega

theorem address_lt (k s : Nat) (js : List Nat) : address k s js < endCount k ^ js.length := by
  induction js with
  | nil => simp [address]
  | cons j js ih => exact addr_lt (slot_digit k s j) ih

theorem address_lane (k s : Nat) (js : List Nat) :
    lane (endCount k) js.length (address k s js) = slotLane k s js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have h := addr_mod (slot_digit k s j) (address k s js)
    rw [List.length_cons, lane]
    rw [show address k s (j :: js) = slotVal k s j - 1 + endCount k * address k s js from rfl,
      h.1, h.2, ih, slotLane]

theorem slotLane_congr {k s s' : Nat} {js : List Nat} (h : ∀ x ∈ js, slotVal k s' x = slotVal k s x) :
    slotLane k s' js = slotLane k s js := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [slotLane, slotLane, h j (by simp), ih fun x hx => h x (by simp [hx])]

theorem slotLane_put {k s j d : Nat} {js : List Nat} (hn : js.Nodup) (hd : d < stateRadix k) :
    slotLane k (putVal k s j d) js + (slotVal k s j - 1) * pos k js j =
      slotLane k s js + (d - 1) * pos k js j := by
  induction js with
  | nil => rfl
  | cons x js ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    have ih := ih h2
    rw [slotLane, slotLane, slotVal_put k s j d x hd, pos]
    by_cases e : x = j
    · subst e
      rw [slotLane_congr (s := s) fun y hy => by
        rw [slotVal_put k s x d y hd, if_neg fun e : y = x => h1 (e ▸ hy)]]
      simp only [beq_self_eq_true, cond_true, ↓reduceIte]
      omega
    · simp only [e, beq_eq_false_iff_ne.mpr e, cond_false, ↓reduceIte]
      omega

/-- Point indicator of a state. -/
def pt (k : Nat) (js : List Nat) (s i : Nat) : Nat := if i = address k s js then 1 else 0

theorem pt_enc (k w s : Nat) (js : List Nat) :
    w <<< (laneBits * slotLane k s js) = enc (endCount k) js.length (fun i => w * pt k js s i) := by
  rw [enc_mul, Nat.shiftLeft_eq, ← address_lane, ← enc_point (address_lt k s js)]
  rfl

theorem line_enc {k b p : Nat} (w : Nat) (js : List Nat) (f : Nat → Nat) (es : List Nat)
    (h : ∀ e ∈ es, slotLane k (f e) js = b + e * p) :
    (w <<< (laneBits * b)) * line p es =
      enc (endCount k) js.length (fun i => (es.map fun e => w * pt k js (f e) i).sum) := by
  induction es with
  | nil => exact (enc_zero _ _).symm
  | cons e es ih =>
    have ih := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons]
    rw [enc_add, ← ih, ← pt_enc, h e (by simp)]
    rw [show line p (e :: es) = (1 <<< (laneBits * (e * p))) + line p es from rfl, Nat.mul_add]
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.mul_add, Nat.pow_add, Nat.mul_assoc]

def credS (q : NamedWitness) (m : Nat) (js : List Nat) (p : NamedPrice) (i : Nat) : Nat :=
  (bif p.2.2.1 == 0 then p.2.2.2 * budget q m p.2.1 else 2 * p.2.2.2) * pt q.names.length js p.1 i

def putS (k : Nat) (js es : List Nat) (p : NamedPrice) (i : Nat) : Nat :=
  (es.map fun e => p.2.2.2 * pt k js (putVal k p.1 p.2.1 (e + 1)) i).sum

def loopS (k : Nat) (js : List Nat) (p : NamedPrice) (i : Nat) : Nat :=
  bif p.2.2.1 == 0 then 0 else putS k js (endsOf k) p i

def moveS (k : Nat) (js : List Nat) (r : Nat) (p : NamedPrice) (i : Nat) : Nat :=
  ((endsOf k).map fun e =>
    p.2.2.2 * pt k js (putVal k (putVal k p.1 p.2.1 (slotVal k p.1 r)) r (e + 1)) i).sum

def childS (q : NamedWitness) (js : List Nat) (p : NamedPrice) (i : Nat) : Nat :=
  putS q.names.length js (singletons q p.2.1) p i +
    (js.map fun r => bif r == p.2.1 then 0 else moveS q.names.length js r p i).sum

theorem endsOf_lt {k e : Nat} (h : e ∈ endsOf k) : e + 1 < stateRadix k := by
  have := List.mem_range.mp h
  unfold endCount at this; unfold stateRadix; omega

theorem creditPts_enc (q : NamedWitness) (m : Nat) (js : List Nat) (ps : List NamedPrice) :
    creditPts q m js ps = enc (endCount q.names.length) js.length
      (fun i => (ps.map fun p => credS q m js p i).sum) := by
  induction ps with
  | nil => exact (enc_zero _ _).symm
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [enc_add, ← ih]
    unfold credS
    rw [← pt_enc]
    rfl

theorem loopPts_enc {k : Nat} {js : List Nat} (hn : js.Nodup) (ps : List NamedPrice) :
    loopPts k js ps = enc (endCount k) js.length (fun i => (ps.map fun p => loopS k js p i).sum) := by
  induction ps with
  | nil => exact (enc_zero _ _).symm
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [enc_add, ← ih]
    unfold loopS putS
    rw [show loopPts k js (p :: ps) = bif p.2.2.1 == 0 then loopPts k js ps else
      (p.2.2.2 <<< (laneBits * (slotLane k p.1 js - (slotVal k p.1 p.2.1 - 1) * pos k js p.2.1))) *
      line (pos k js p.2.1) (endsOf k) + loopPts k js ps from rfl]
    cases p.2.2.1 == 0
    · simp only [cond_false]
      rw [line_enc _ js (fun e => putVal k p.1 p.2.1 (e + 1))]
      intro e he
      have h := slotLane_put (s := p.1) (j := p.2.1) hn (endsOf_lt he)
      have h0 := slotLane_put (k := k) (s := p.1) (j := p.2.1) (d := 1) hn (by unfold stateRadix; omega)
      rw [Nat.add_sub_cancel] at h
      simp only [Nat.sub_self, Nat.zero_mul] at h0
      omega
    · simp only [cond_true, enc_zero, Nat.zero_add]

theorem singletons_lt {q : NamedWitness} {j e : Nat} (h : e ∈ singletons q j) :
    e + 1 < stateRadix q.names.length := by
  unfold singletons at h; unfold stateRadix
  dsimp only at h
  split at h
  · simp at h; omega
  · have := List.mem_range.mp (List.mem_filter.mp h).1; omega

theorem singPts_enc {q : NamedWitness} {js : List Nat} (hn : js.Nodup) (j : Nat) (ps : List NamedPrice)
    (hp : ∀ p ∈ ps, p.2.1 = j ∧ slotVal q.names.length p.1 j = 0) :
    singPts q.names.length js ps * line (pos q.names.length js j) (singletons q j) =
      enc (endCount q.names.length) js.length
        (fun i => (ps.map fun p => putS q.names.length js (singletons q p.2.1) p i).sum) := by
  induction ps with
  | nil => rw [show singPts q.names.length js [] = 0 from rfl, Nat.zero_mul]; exact (enc_zero _ _).symm
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := hp p (by simp)
    simp only [List.map_cons, List.sum_cons]
    rw [enc_add, ← ih fun x hx => hp x (by simp [hx])]
    rw [show singPts q.names.length js (p :: ps) =
      (p.2.2.2 <<< (laneBits * slotLane q.names.length p.1 js)) + singPts q.names.length js ps from rfl,
      Nat.add_mul]
    unfold putS
    rw [h1, line_enc _ js (fun e => putVal q.names.length p.1 j (e + 1))]
    intro e he
    have h := slotLane_put (s := p.1) (j := j) hn (singletons_lt he)
    rw [h2, Nat.add_sub_cancel] at h
    simpa using h

theorem movePts_enc {k : Nat} {js : List Nat} (hn : js.Nodup) {j r : Nat} (hr : r ≠ j) (ps : List NamedPrice)
    (hp : ∀ p ∈ ps, p.2.1 = j ∧ slotVal k p.1 j = 0) :
    movePts k js j r ps * line (pos k js r) (endsOf k) =
      enc (endCount k) js.length (fun i => (ps.map fun p => moveS k js r p i).sum) := by
  induction ps with
  | nil => rw [show movePts k js j r [] = 0 from rfl, Nat.zero_mul]; exact (enc_zero _ _).symm
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := hp p (by simp)
    simp only [List.map_cons, List.sum_cons]
    rw [enc_add, ← ih fun x hx => hp x (by simp [hx])]
    rw [show movePts k js j r (p :: ps) =
      (p.2.2.2 <<< (laneBits * (slotLane k p.1 js + (slotVal k p.1 r - 1) * pos k js j
        - (slotVal k p.1 r - 1) * pos k js r))) + movePts k js j r ps from rfl, Nat.add_mul]
    unfold moveS
    rw [h1, line_enc _ js (fun e => putVal k (putVal k p.1 j (slotVal k p.1 r)) r (e + 1))]
    intro e he
    have hs := slotVal_lt k p.1 r
    have a1 := slotLane_put (s := p.1) (j := j) hn hs
    have a2 := slotLane_put (s := putVal k p.1 j (slotVal k p.1 r)) (j := r) hn (endsOf_lt he)
    have a3 := slotLane_put (k := k) (s := putVal k p.1 j (slotVal k p.1 r)) (j := r) (d := 1) hn
      (by unfold stateRadix; omega)
    rw [slotVal_put k _ _ _ r hs, if_neg hr] at a2 a3
    rw [h2] at a1
    simp only [Nat.zero_sub, Nat.sub_self, Nat.zero_mul, Nat.add_sub_cancel] at a1 a2 a3
    omega

theorem sum_comm {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum = (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, sum_zero]
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, sum_add]

theorem childOne_enc {q : NamedWitness} {js : List Nat} (hn : js.Nodup) (j : Nat) (ps : List NamedPrice)
    (hp : ∀ p ∈ ps, p.2.1 = j ∧ slotVal q.names.length p.1 j = 0) :
    childOne q js j ps = enc (endCount q.names.length) js.length
      (fun i => (ps.map fun p => childS q js p i).sum) := by
  have key (rs : List Nat) (acc : Nat) :
      rs.foldr (fun r acc => bif r == j then acc else
        movePts q.names.length js j r ps * line (pos q.names.length js r) (endsOf q.names.length) + acc) 0 =
      enc (endCount q.names.length) js.length (fun i => (rs.map fun r =>
        (ps.map fun p => bif r == p.2.1 then 0 else moveS q.names.length js r p i).sum).sum) := by
    induction rs with
    | nil => exact (enc_zero _ _).symm
    | cons r rs ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [enc_add, ih]
      have e (i : Nat) : (ps.map fun p => bif r == p.2.1 then 0 else moveS q.names.length js r p i).sum =
          bif r == j then 0 else (ps.map fun p => moveS q.names.length js r p i).sum := by
        rw [sum_ext fun p hx => by rw [(hp p hx).1]]
        cases r == j
        · rfl
        · exact sum_zero ps
      simp only [e]
      by_cases h : r = j
      · subst h; simp only [beq_self_eq_true, cond_true, enc_zero, Nat.zero_add]
      · simp only [beq_eq_false_iff_ne.mpr h, cond_false]
        rw [movePts_enc hn h ps hp]
  have main : childOne q js j ps =
      singPts q.names.length js ps * line (pos q.names.length js j) (singletons q j) +
      js.foldr (fun r acc => bif r == j then acc else
        movePts q.names.length js j r ps * line (pos q.names.length js r) (endsOf q.names.length) + acc) 0 := by
    cases ps with
    | cons p ps => rfl
    | nil =>
      have := key js 0
      simp only [List.map_nil, List.sum_nil, sum_zero, enc_zero] at this
      rw [this]
      show 0 = 0 * _ + 0
      rw [Nat.zero_mul]
  rw [main, key js 0, singPts_enc hn j ps hp, ← enc_add]
  apply enc_ext
  intro i _
  simp only [childS, sum_add]
  rw [sum_comm]

theorem get_build (n j M m : Nat) (ps : List (Nat × NamedPrice))
    (h : ∀ t, t < n → has M (j + t) = has m t) :
    ((Tree.build n j ps).get m).filter (fun p => p.1 == M) = ps.filter fun p => p.1 == M := by
  induction n generalizing j m ps with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (by omega)
    have hs : ∀ t, t < n → has M (j + 1 + t) = has (m / 2) t := by
      intro t ht
      rw [show j + 1 + t = j + (t + 1) by omega, h (t + 1) (by omega), has_eq, has_eq, Nat.testBit_succ]
    have hm : has m 0 = (m % 2 == 1) := rfl
    have ff (c : Nat × NamedPrice → Bool) (hc : ∀ p, p.1 = M → c p = true) :
        (ps.filter c).filter (fun p => p.1 == M) = ps.filter fun p => p.1 == M := by
      rw [List.filter_filter]
      congr 1; funext p
      by_cases e : p.1 = M
      · simp [e, hc p e]
      · simp [e]
    rw [Tree.build, Tree.get]
    rcases Nat.mod_two_eq_zero_or_one m with e | e
    · rw [show (m % 2 == 0) = true by simp [e], cond_true, ih _ _ _ hs, ff]
      intro p hp; rw [hp]; simpa [e] using h0.trans hm
    · rw [show (m % 2 == 0) = false by simp [e], cond_false, ih _ _ _ hs, ff]
      intro p hp; rw [hp]; simpa [e] using h0.trans hm

theorem tree_at (n k m : Nat) (ps : List NamedPrice) :
    (Tree.build n 0 (ps.map fun p => (occupiedMask k p.1, p))).at m =
      ps.filter fun p => occupiedMask k p.1 == m := by
  rw [Tree.at, get_build n 0 m m _ fun t _ => by rw [Nat.zero_add]]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    cases occupiedMask k p.1 == m
    · exact ih
    · exact congrArg (p :: ·) ih

/-! ## Price moves: agreement with `transfer` on legal rows -/

theorem mask_spec {k : Nat} (hk : k = 2 ∨ k = 3) (s : Nat) :
    occupiedMask k s < 64 ∧ ∀ j, j < k + 3 → has (occupiedMask k s) j = !(slotVal k s j == 0) := by
  have gen (f : Nat → Bool) (n : Nat) (hn : n = 5 ∨ n = 6) :
      (List.range n).foldr (fun j m => if f j then m else m + bit j) 0 < 64 ∧
      ∀ j, j < n → has ((List.range n).foldr (fun j m => if f j then m else m + bit j) 0) j = !(f j) := by
    have fin : ∀ b0 b1 b2 b3 b4 b5 : Bool, ∀ g : Nat → Bool, g = (fun j => look false [b0, b1, b2, b3, b4, b5] j) →
        ((List.range n).foldr (fun j m => if g j then m else m + bit j) 0 < 64 ∧
        ∀ j, j < n → has ((List.range n).foldr (fun j m => if g j then m else m + bit j) 0) j = !(g j)) := by
      intro b0 b1 b2 b3 b4 b5 g hg
      subst hg
      rcases hn with rfl | rfl <;> revert b0 b1 b2 b3 b4 b5 <;> decide +kernel
    have h := fin (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) _ rfl
    have agree : ∀ j, j < n → look false [f 0, f 1, f 2, f 3, f 4, f 5] j = f j := by
      intro j hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have e : ∀ L : List Nat, (∀ j ∈ L, j < n) →
        L.foldr (fun j m => if look false [f 0, f 1, f 2, f 3, f 4, f 5] j then m else m + bit j) 0 =
        L.foldr (fun j m => if f j then m else m + bit j) 0 := by
      intro L hL
      induction L with
      | nil => rfl
      | cons x L ih => rw [List.foldr_cons, List.foldr_cons, ih fun y hy => hL y (by simp [hy]),
          agree x (hL x (by simp))]
    rw [e _ fun j hj => List.mem_range.mp hj] at h
    exact ⟨h.1, fun j hj => by rw [h.2 j hj, agree j hj]⟩
  exact gen (fun j => slotVal k s j == 0) (k + 3) (by omega)

theorem mask_add : ∀ m, m < 64 → ∀ j, j < 6 → has m j = false →
    ∀ x, x < 6 → has (m + bit j) x = (has m x || x == j) := by decide +kernel

theorem mask_sub : ∀ m, m < 64 → ∀ j, j < 6 → has m j = true → m - bit j + bit j = m := by decide +kernel

theorem debit_total {k m : Nat} {js : List Nat} (hjs : js = fields k m) {i : Nat}
    (hl : legal k m js 0 i = true) (w s : Nat) :
    total k false (debit k m w s) i = w * pt k js s i ∧ total k true (debit k m w s) i = 0 := by
  subst hjs
  unfold debit pt
  by_cases h : legal k m (fields k m) 0 (address k s (fields k m)) = true
  · simp [h, total, amount, incidence]
  · have : i ≠ address k s (fields k m) := fun e => h (e ▸ hl)
    simp [h, total, this]

theorem sum_filter {α : Type} (c : α → Bool) (f : α → Nat) (xs : List α) :
    ((xs.filter c).map f).sum = (xs.map fun x => if c x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.filter_cons]; cases h : c x <;> simp [h, ih]

theorem sum_pull {α : Type} [DecidableEq α] (f : α → Nat) {xs : List α} {a : α} (hn : xs.Nodup) (ha : a ∈ xs) :
    (xs.map f).sum = (xs.map fun x => if x = a then 0 else f x).sum + f a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.sum_cons]
    by_cases e : x = a
    · subst e
      rw [if_pos rfl, sum_ext (g := fun y => if y = x then 0 else f y) fun y hy => by
        rw [if_neg fun e : y = x => h1 (e ▸ hy)]]
      omega
    · rw [if_neg e, ih h2 (by rcases List.mem_cons.mp ha with h | h; exact absurd h.symm e; exact h)]
      omega

theorem sum_eq_zero {α : Type} {f : α → Nat} {xs : List α} (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 :=
  (sum_ext h).trans (sum_zero xs)

theorem fields_nodup (k m : Nat) : (fields k m).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem mem_fields {k m j : Nat} : j ∈ fields k m ↔ j < k + 3 ∧ has m j = true := by
  simp [fields, labelsOf]

/-- What the packed columns add for one price in group `m`. -/
def credC (q : NamedWitness) (m : Nat) (js : List Nat) (p : NamedPrice) (i : Nat) : Nat :=
  if occupiedMask q.names.length p.1 == m then credS q m js p i else 0
def loopC (q : NamedWitness) (m : Nat) (js : List Nat) (p : NamedPrice) (i : Nat) : Nat :=
  if occupiedMask q.names.length p.1 == m then loopS q.names.length js p i else 0
def childC (q : NamedWitness) (m : Nat) (js : List Nat) (p : NamedPrice) (i : Nat) : Nat :=
  (js.map fun j => if occupiedMask q.names.length p.1 == m - bit j then
    (if p.2.1 == j && p.2.2.1 == 0 then childS q js p i else 0) else 0).sum

theorem price_step {q : NamedWitness} (hk : q.names.length = 2 ∨ q.names.length = 3) {m i : Nat}
    (hm : m < 64) (hl : legal q.names.length m (fields q.names.length m) 0 i = true) {p : NamedPrice}
    (hp : priceOK q p = true) (hop : (p.2.2.1 != 1) = true) :
    total q.names.length true (transfer q m p) i + (loopC q m (fields q.names.length m) p i +
      childC q m (fields q.names.length m) p i) =
    total q.names.length false (transfer q m p) i + credC q m (fields q.names.length m) p i := by
  obtain ⟨s, j, op, w⟩ := p
  have db := fun w s => debit_total rfl hl w s
  obtain ⟨m1, m2⟩ := mask_spec hk s
  simp only [priceOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨_, hj⟩, _⟩, _⟩, hp⟩ := hp
  dsimp only at hop
  simp only [transfer, loopC, childC, credC]
  generalize hkk : q.names.length = k at *
  generalize hM : occupiedMask k s = M at *
  by_cases h2 : op = 2
  · subst h2
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨_, h9⟩, _⟩, _⟩ := hp
    have hc : ((fields k m).map fun j' => if (M == m - bit j') = true then
        (if (j == j' && 2 == 0) = true then childS q (fields k m) (s, j, 2, w) i else 0) else 0).sum = 0 := by
      exact sum_eq_zero fun x _ => by simp
    rw [hc]
    by_cases hmm : m = M
    · subst hmm
      have old := slotVal_lt k s j
      have hmem : slotVal k s j - 1 ∈ endsOf k := List.mem_range.mpr (slot_digit k s j)
      have pull := sum_pull (fun e => w * pt k (fields k m) (putVal k s j (e + 1)) i)
        (show (endsOf k).Nodup from List.nodup_range) hmem
      rw [Nat.sub_add_cancel (by omega), putVal_self] at pull
      have e1 : total k true ((endsOf k).flatMap fun e => if (e + 1 == slotVal k s j) = true then [] else
          debit k m w (putVal k s j (e + 1))) i = 0 := by
        rw [total_flatMap]
        exact sum_eq_zero fun e _ => by split; rfl; exact (db _ _).2
      have e2 : total k false ((endsOf k).flatMap fun e => if (e + 1 == slotVal k s j) = true then [] else
          debit k m w (putVal k s j (e + 1))) i = ((endsOf k).map fun e => if e = slotVal k s j - 1 then 0 else
          w * pt k (fields k m) (putVal k s j (e + 1)) i).sum := by
        rw [total_flatMap]
        refine sum_ext fun e _ => ?_
        by_cases h : e + 1 = slotVal k s j
        · rw [if_pos (by simp [h]), if_pos (by omega)]; rfl
        · rw [if_neg (by simp [h]), if_neg (by omega)]; exact (db _ _).1
      simp only [beq_self_eq_true, bne_self_eq_false, Bool.and_false, Bool.or_false, Bool.false_eq_true,
        Bool.false_and, ↓reduceIte, total_append, e1, e2, loopS, putS, credS, hkk,
        show ((2 : Nat) == 0) = false from rfl, cond_false]
      rw [show (List.map (fun e => w * pt k (fields k m) (putVal k s j (e + 1)) i) (endsOf k)).sum = _ from pull]
      have t1 : total k true [(true, w, Shape.point (address k s (fields k m)))] i = w * pt k (fields k m) s i := by
        simp [total, amount, incidence, pt]
      have t2 : total k false [(true, w, Shape.point (address k s (fields k m)))] i = 0 := by
        simp [total, amount]
      rw [t1, t2, Nat.mul_assoc 2]
      omega
    · have h1 : (M == m) = false := beq_eq_false_iff_ne.mpr (Ne.symm hmm)
      have h3 : (m != M) = true := by simpa [bne_iff_ne] using hmm
      simp [h1, h3, total_nil]
  · have h0 : op = 0 := by
      have h2' : (op == 2) = false := beq_eq_false_iff_ne.mpr h2
      have h1' : op ≠ 1 := by simpa [bne_iff_ne] using hop
      simp only [h2', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
      rcases hp.2 with h | h
      · exact h.1
      · exact absurd h.1.1 h1'
    subst h0
    have hold : slotVal k s j = 0 := by
      simp only [show ((0 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        beq_iff_eq] at hp
      exact hp.1.1
    have hMj : has M j = false := by rw [m2 j hj, hold]; rfl
    have hj6 : j < 6 := by omega
    have hbit : 0 < bit j := by rw [bit, Nat.one_shiftLeft]; exact Nat.two_pow_pos j
    simp only [show ((0 : Nat) == 2) = false from rfl, show ((0 : Nat) != 2) = true from rfl,
      show ((0 : Nat) == 0) = true from rfl, show ((0 : Nat) == 1) = false from rfl, Bool.false_and,
      Bool.true_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, loopS, cond_true, ite_self, Nat.zero_add,
      Bool.and_true]
    by_cases hmm : m = M
    · subst hmm
      have h1 : (m != m + bit j) = true := by rw [bne_iff_ne]; omega
      have hc : ((fields k m).map fun j' => if (m == m - bit j') = true then
          (if (j == j') = true then childS q (fields k m) (s, j, 0, w) i else 0) else 0).sum = 0 := by
        refine sum_eq_zero fun x hx => ?_
        by_cases e : j = x
        · subst e; rw [(mem_fields.mp hx).2] at hMj; cases hMj
        · simp [e]
      rw [hc]
      simp [h1, total, amount, incidence, credS, pt, hkk]
    · have h1 : (M == m) = false := beq_eq_false_iff_ne.mpr (Ne.symm hmm)
      have h3 : (m != M) = true := by simpa [bne_iff_ne] using hmm
      have h3' : (m == M) = false := beq_eq_false_iff_ne.mpr hmm
      by_cases hc : m = M + bit j
      · have hb : (m != M + bit j) = false := by simp [hc]
        have hadd := mask_add M m1 j hj6 hMj
        rw [← hc] at hadd
        have hmj : has m j = true := by rw [hadd j hj6]; simp
        have hjm : j ∈ fields k m := mem_fields.mpr ⟨hj, hmj⟩
        have hsub : M = m - bit j := by omega
        have hF : fields k M = (fields k m).filter (fun r => !(r == j)) := by
          simp only [fields, List.filter_filter]
          refine List.filter_congr fun x hx => ?_
          have hx : x < k + 3 := by simpa [labelsOf] using hx
          rw [hadd x (by omega)]
          by_cases e : x = j
          · subst e; simp [hMj]
          · rw [beq_eq_false_iff_ne.mpr e]; cases has M x <;> rfl
        have e1 : ((fields k m).map fun j' => if (M == m - bit j') = true then
            (if (j == j') = true then childS q (fields k m) (s, j, 0, w) i else 0) else 0).sum =
            childS q (fields k m) (s, j, 0, w) i := by
          rw [sum_pull _ (fields_nodup k m) hjm, ← hsub]
          rw [sum_ext (g := fun _ => 0) fun x _ => by
            by_cases e : x = j
            · simp [e]
            · simp [e, Ne.symm e], sum_zero]
          simp
        have f1 : total k true ((singletons q j).flatMap fun e => debit k m w (putVal k s j (e + 1))) i = 0 := by
          rw [total_flatMap]
          exact sum_eq_zero fun e _ => (db _ _).2
        have f2 : total k true ((fields k M).flatMap fun pre => (endsOf k).flatMap fun e =>
            debit k m w (putVal k (putVal k s j (slotVal k s pre)) pre (e + 1))) i = 0 := by
          rw [total_flatMap]
          refine sum_eq_zero fun r _ => ?_
          rw [total_flatMap]
          exact sum_eq_zero fun e _ => (db _ _).2
        have g1 : total k false ((singletons q j).flatMap fun e => debit k m w (putVal k s j (e + 1))) i =
            putS k (fields k m) (singletons q j) (s, j, 0, w) i := by
          rw [total_flatMap]
          exact sum_ext fun e _ => (db _ _).1
        have g2 : total k false ((fields k M).flatMap fun pre => (endsOf k).flatMap fun e =>
            debit k m w (putVal k (putVal k s j (slotVal k s pre)) pre (e + 1))) i =
            ((fields k m).map fun r => bif r == j then 0 else moveS k (fields k m) r (s, j, 0, w) i).sum := by
          rw [total_flatMap, hF, sum_filter]
          refine sum_ext fun r _ => ?_
          cases r == j
          · simp only [Bool.not_false, ↓reduceIte, cond_false]
            rw [total_flatMap]
            exact sum_ext fun e _ => (db _ _).1
          · rfl
        rw [e1]
        simp only [h1, h3, hb, Bool.and_false, Bool.false_eq_true, ↓reduceIte, total_append, f1, f2, g1, g2,
          childS, hkk]
        omega
      · have hb : (m != M + bit j) = true := by simpa [bne_iff_ne] using hc
        have e1 : ((fields k m).map fun j' => if (M == m - bit j') = true then
            (if (j == j') = true then childS q (fields k m) (s, j, 0, w) i else 0) else 0).sum = 0 := by
          refine sum_eq_zero fun x hx => ?_
          by_cases e : j = x
          · subst e
            have := mask_sub m hm j hj6 (mem_fields.mp hx).2
            rw [if_neg (by rw [beq_iff_eq]; omega)]
          · simp [e]
        rw [e1]
        simp [h1, h3, hb, total_nil]

/-! ## Bounds and soundness -/

theorem sum_le {α : Type} {f g : α → Nat} {xs : List α} (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem sum_le_const {α : Type} {f : α → Nat} {xs : List α} {c : Nat} (h : ∀ x ∈ xs, f x ≤ c) :
    (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem pt_le (k : Nat) (js : List Nat) (s i : Nat) : pt k js s i ≤ 1 := by
  unfold pt; split <;> omega

theorem mul_pt_le (w k : Nat) (js : List Nat) (s i : Nat) : w * pt k js s i ≤ w := by
  simpa using Nat.mul_le_mul_left w (pt_le k js s i)

theorem budget_le {q : NamedWitness} (hf : (q.floors.all fun f => Nat.ble f 8) = true) (m j : Nat) :
    budget q m j ≤ 8 := by
  unfold budget
  dsimp only
  split
  · omega
  · have (h : Nat) : q.floors[h]?.getD 0 ≤ 8 := by
      cases e : q.floors[h]? with
      | none => simp
      | some v => exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hf v (List.mem_of_getElem? e))
    have := this ((other q)[j - q.names.length]?.getD 4)
    omega

theorem credC_le {q : NamedWitness} (hf : (q.floors.all fun f => Nat.ble f 8) = true) (m : Nat)
    (js : List Nat) (p : NamedPrice) (i : Nat) : credC q m js p i ≤ 8 * p.2.2.2 := by
  unfold credC credS
  split
  · refine Nat.le_trans (mul_pt_le _ _ _ _ _) ?_
    cases p.2.2.1 == 0
    · simp only [cond_false]; omega
    · simpa [Nat.mul_comm] using Nat.mul_le_mul_left p.2.2.2 (budget_le hf m p.2.1)
  · omega

theorem endsOf_length (k : Nat) : (endsOf k).length = endCount k := List.length_range

theorem loopC_le {q : NamedWitness} (hR : endCount q.names.length ≤ 11) (m : Nat) (js : List Nat)
    (p : NamedPrice) (i : Nat) : loopC q m js p i ≤ 11 * p.2.2.2 := by
  unfold loopC loopS putS
  split
  · cases p.2.2.1 == 0
    · refine Nat.le_trans (sum_le_const fun e _ => mul_pt_le p.2.2.2 _ _ _ _) ?_
      rw [endsOf_length]; exact Nat.mul_le_mul_right _ hR
    · exact Nat.zero_le _
  · omega

theorem childC_le {q : NamedWitness} (hR : endCount q.names.length ≤ 11) (m : Nat) {js : List Nat}
    (hn : js.length ≤ 4) (p : NamedPrice) (i : Nat) : childC q m js p i ≤ 208 * p.2.2.2 := by
  have h1 : putS q.names.length js (singletons q p.2.1) p i ≤ 8 * p.2.2.2 := by
    refine Nat.le_trans (sum_le_const fun e _ => mul_pt_le p.2.2.2 _ _ _ _) (Nat.mul_le_mul_right _ ?_)
    unfold singletons; dsimp only; split
    · simp
    · exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have h2 : (js.map fun r => bif r == p.2.1 then 0 else moveS q.names.length js r p i).sum ≤
      4 * (11 * p.2.2.2) := by
    refine Nat.le_trans (sum_le_const (c := 11 * p.2.2.2) fun r _ => ?_) (Nat.mul_le_mul_right _ hn)
    cases r == p.2.1
    · refine Nat.le_trans (sum_le_const fun e _ => mul_pt_le p.2.2.2 _ _ _ _) ?_
      rw [endsOf_length]; exact Nat.mul_le_mul_right _ hR
    · exact Nat.zero_le _
  refine Nat.le_trans (sum_le_const (c := 52 * p.2.2.2) fun j _ => ?_)
    (Nat.le_trans (Nat.mul_le_mul_right _ hn) (by omega))
  split
  · split
    · unfold childS; omega
    · omega
  · omega

theorem price_sum_le {f : NamedPrice → Nat} {c : Nat} (ps : List NamedPrice) (h : ∀ p, f p ≤ c * p.2.2.2) :
    (ps.map f).sum ≤ c * (ps.map (·.2.2.2)).sum := by
  rw [← sum_mul]; exact sum_le fun p _ => h p

theorem look_map {β : Type} (d : β) (f : Nat → β) {n i : Nat} (h : i < n) :
    look d ((List.range n).map f) i = f i := by
  rw [look_eq, List.getElem?_map, List.getElem?_range h]; rfl

theorem tabs_A (q : NamedWitness) (n : Nat) (hn : n < 4) (h : Nat) (hh : h < 5) :
    (mkTabs q).A n h = digits (endCount q.names.length) (laneBits * endCount q.names.length ^ n) (letA q h) := by
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
  rcases hn' with rfl | rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem spread_sum (k n : Nat) (ls : List (Nat × Nat)) :
    (ls.map fun x => x.1 * spread k n x.2).sum = digits (endCount k) (laneBits * endCount k ^ n)
      (fun e => (ls.map fun x => x.1 * (if has x.2 e then 1 else 0)).sum) := by
  induction ls with
  | nil => exact (d_zero _ _).symm
  | cons x ls ih => simp only [List.map_cons, List.sum_cons, d_add, d_mul, ih]; rfl

theorem tabs_B (q : NamedWitness) (n : Nat) (hn : n < 4) (h : Nat) (hh : h < 5) :
    (mkTabs q).B n h = digits (endCount q.names.length) (laneBits * endCount q.names.length ^ n) (letL q h) := by
  have key := spread_sum q.names.length n (losses q h)
  refine Eq.trans ?_ key
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
  rcases hn' with rfl | rfl | rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem letA_le (q : NamedWitness) (h e : Nat) : letA q h e ≤ 1 := by
  unfold letA; split <;> omega

theorem letL_le (q : NamedWitness) (h : Nat) (hh : h < 5) (e : Nat) : letL q h e ≤ (mkTabs q).Z := by
  have h1 : letL q h e ≤ ((losses q h).map (·.1)).sum := by
    refine sum_le fun x _ => ?_
    split <;> omega
  refine Nat.le_trans h1 ?_
  show _ ≤ ((losses q 0).map (·.1)).sum + (((losses q 1).map (·.1)).sum + (((losses q 2).map (·.1)).sum +
    (((losses q 3).map (·.1)).sum + (((losses q 4).map (·.1)).sum + 0))))
  have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

theorem fixPts_enc (k : Nat) (C : List (List (Nat × Nat))) (js : List Nat) :
    fixPts k C js = enc (endCount k) js.length (fun i => fixSum k C js * fixAt k js i) := by
  unfold fixPts
  match js with
  | [] => simp [fixSum, enc_zero]
  | _ :: _ :: _ => simp only [fixSum, Nat.zero_mul, enc_zero, Nat.zero_shiftLeft]
  | [j] =>
    rw [enc_mul, Nat.shiftLeft_eq]
    by_cases hj : j < k
    · congr 1
      have hb : 8 + j < endCount k ^ [j].length := by simp [endCount]; omega
      have := enc_point hb
      rw [show lane (endCount k) [j].length (8 + j) = 8 + j by
        simp [lane]; exact Nat.mod_eq_of_lt (by unfold endCount; omega)] at this
      rw [List.headD_cons, ← this]
      apply enc_ext
      intro i _
      simp [fixAt, hj]
    · have : Nat.blt j k = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact hj
      simp [fixSum, this]

theorem childPts_enc {q : NamedWitness} (hp : ∀ p ∈ q.prices, priceOK q p = true) (m : Nat) {js : List Nat}
    (hn : js.Nodup) : childPts q (mkTabs q).T m js = enc (endCount q.names.length) js.length
      (fun i => (q.prices.map fun p => childC q m js p i).sum) := by
  have key (rs : List Nat) : rs.foldr (fun j acc => childOne q js j
      (((mkTabs q).T.at (m - bit j)).filter fun p => p.2.1 == j && p.2.2.1 == 0) + acc) 0 =
      enc (endCount q.names.length) js.length (fun i => (rs.map fun j => (q.prices.map fun p =>
        if occupiedMask q.names.length p.1 == m - bit j then
          (if p.2.1 == j && p.2.2.1 == 0 then childS q js p i else 0) else 0).sum).sum) := by
    induction rs with
    | nil => exact (enc_zero _ _).symm
    | cons j rs ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      rw [enc_add, ih, show (mkTabs q).T.at (m - bit j) = _ from tree_at _ _ _ _]
      congr 1
      rw [childOne_enc hn j]
      · simp only [sum_filter]
      · intro p hx
        obtain ⟨hx, h1⟩ := List.mem_filter.mp hx
        have ok := hp p (List.mem_filter.mp hx).1
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        refine ⟨h1.1, ?_⟩
        obtain ⟨s, j', op, w⟩ := p
        obtain ⟨rfl, rfl⟩ := h1
        simp [priceOK] at ok
        exact ok.2.1.1
  unfold childPts
  rw [key js]
  apply enc_ext
  intro i _
  rw [sum_comm]
  rfl

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := by simpa [Nat.blt_eq] using h

theorem group_sound {q : NamedWitness} (hk : q.names.length = 2 ∨ q.names.length = 3)
    (hp : ∀ p ∈ q.prices, priceOK q p = true) (hop : ∀ p ∈ q.prices, (p.2.2.1 != 1) = true)
    (hf : (q.floors.all fun f => Nat.ble f 8) = true) (hW : Nat.blt (256 * (mkTabs q).W) small = true)
    {m i : Nat} (hm : m < 64) (hn : (fields q.names.length m).length ≤ 4) (hne : fields q.names.length m ≠ [])
    (hi : i < width q.names.length (fields q.names.length m))
    (hl : legal q.names.length m (fields q.names.length m) 0 i = true)
    (hg : group q (mkTabs q) m = true) : 0 ≤ score q m i := by
  have hR : endCount q.names.length ≤ 11 := by unfold endCount; omega
  have hC : ∀ x ∈ fields q.names.length m, look [] (mkTabs q).C x =
      (choices q x).map fun h => (h, depart q x h) :=
    fun x hx => look_map [] _ (mem_fields.mp hx).1
  have hnd := fields_nodup q.names.length m
  have steps := fun p hx => price_step hk hm hl (hp p hx) (hop p hx)
  simp only [group, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, hg⟩ := hg
  rw [asg_eq q _ hC] at b1 b2 b3 b4 hg
  have b1 := lt_of_blt b1
  have b2 := lt_of_blt b2
  have b3 := lt_of_blt b3
  have b4 := lt_of_blt b4
  have hW := lt_of_blt hW
  have hg := Nat.eq_of_beq_eq_true hg
  rw [show (mkTabs q).T.at m = _ from tree_at _ _ _ _, creditPts_enc, loopPts_enc hnd, childPts_enc hp m hnd,
    fixPts_enc, geo_eq, fullRow_eq] at hg
  simp only [sum_filter] at hg
  unfold width at hi
  generalize hjs : fields q.names.length m = js at *
  obtain ⟨⟨Dp, p1, p2, p3, _, p5, _⟩, ⟨Dn, n1, n2, n3, _, n5, _⟩, ⟨Dc, c1, c2, _, c4, _, c6⟩⟩ :=
    cells_rep (R := endCount q.names.length) (a := letA q) (l := letL q) (Z := (mkTabs q).Z) (letA_le q)
      (letL_le q) (E := (mkTabs q).E) (n := js.length) (asgOf q js)
      (fun ds => esOf q (asgOf q js ds).used) (assignments q js) (by
        intro ds hds
        obtain ⟨h1, h2, h3⟩ := assignments_spec q js ds hds
        obtain ⟨_, u2, _, _, u5⟩ := asgOf_spec q js ds h1 h2 h3
        exact ⟨h1, look_map (Row.mk [] 0 0 0) _ u2, u5, esOf_lt q _⟩)
  dsimp only at p3 p5 n3 n5 c4 c6
  have hsm : small < 2 ^ laneBits := by decide
  rw [p1, n1, c1, ev_eq (R := endCount q.names.length) (a := letA q) (l := letL q) js.length
    (fun n hn' h hh => tabs_A q n (by omega) h hh) (fun n hn' h hh => tabs_B q n (by omega) h hh)
    (fun c => by have := p2 c; omega) (fun c => by have := n2 c; omega) (fun c => by have := c2 c; omega)] at hg
  simp only [show ∀ a b c, Tri.p (Tri.mk a b c) = a from fun _ _ _ => rfl,
    show ∀ a b c, Tri.n (Tri.mk a b c) = b from fun _ _ _ => rfl, ← enc_add, funext p3, funext n3, funext c4] at hg
  have w1 := fun i => price_sum_le q.prices fun p => credC_le hf m js p i
  have w2 := fun i => price_sum_le q.prices fun p => loopC_le hR m js p i
  have w3 := fun i => price_sum_le q.prices fun p => childC_le hR m hn p i
  have hW' : (mkTabs q).W = (q.prices.map (·.2.2.2)).sum := rfl
  rw [hW'] at hW
  generalize (q.prices.map (·.2.2.2)).sum = W at *
  have fx (i : Nat) : fixSum q.names.length (mkTabs q).C js * fixAt q.names.length js i ≤
      fixSum q.names.length (mkTabs q).C js := by
    have : fixAt q.names.length js i ≤ 1 := by unfold fixAt; split <;> (try split) <;> omega
    simpa using Nat.mul_le_mul_left (fixSum q.names.length (mkTabs q).C js) this
  have c7 (i : Nat) := Nat.le_trans (c6 i) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (mkTabs q).Z hn))
  have main := lanes_sound (fun i => by
      have := p5 i; have := w1 i; have := fx i
      unfold credC at *; unfold small bias at *; omega) (fun i => by
      have := n5 i; have := c7 i; have := w2 i; have := w3 i
      unfold loopC childC at *; unfold small bias at *; omega) (fun i => by split <;> omega) hg hi (by simp [hl])
  have psum : (q.prices.map fun p => total q.names.length true (transfer q m p) i).sum +
      ((q.prices.map fun p => loopC q m js p i).sum + (q.prices.map fun p => childC q m js p i).sum) =
      (q.prices.map fun p => total q.names.length false (transfer q m p) i).sum +
      (q.prices.map fun p => credC q m js p i).sum := by
    rw [← sum_add, ← sum_add, ← sum_add]
    exact sum_ext steps
  have rect := rect_total q js hne hC i hi
  simp only [sum_add, WA, WB] at rect
  unfold score scalar pieces changes
  rw [hjs, total_append, total_append, rect.1, rect.2, total_flatMap, total_flatMap]
  unfold credC loopC childC at *
  omega

theorem fields_zero (k : Nat) : fields k 0 = [] := by
  simp [fields, has_zero]

theorem checkFast_wellFormed (q : NamedWitness) (ms : List Nat) (hp : checkFast q ms = true) :
    wellFormed q = true := by
  simp only [checkFast, Bool.and_eq_true] at hp
  exact hp.1.1.1.1.1.2

theorem checkFast_scale_le_empty (q : NamedWitness) (ms : List Nat) (hp : checkFast q ms = true) :
    (q.scale : Int) ≤ score q 0 0 := by
  simp only [checkFast, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.1.1.1.1.2

theorem checkFast_scale_pos (q : NamedWitness) (ms : List Nat) (hp : checkFast q ms = true) :
    0 < q.scale := by
  have h := checkFast_wellFormed q ms hp
  simp only [wellFormed, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem checkFast_sound (q : NamedWitness) (ms : List Nat) (hp : checkFast q ms = true)
    (m i : Nat) (h : LegalRow q.names.length m i) : 0 ≤ score q m i := by
  obtain ⟨hm, hs, hi, hl⟩ := h
  have hw := checkFast_wellFormed q ms hp
  have h0 := checkFast_scale_le_empty q ms hp
  simp only [checkFast, coverage, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨rfl, _⟩, _⟩, hop⟩, hf⟩, hW⟩, hg⟩ := hp
  simp only [wellFormed, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
  have hk := hw.1.1.1.1.1.2
  have hpr := List.all_eq_true.mp hw.2.2
  by_cases hm0 : m = 0
  · subst hm0
    rw [fields_zero] at hi
    have : i = 0 := by simpa [width] using hi
    subst this
    omega
  · have hm64 : m < 64 := by
      rcases hk with hk | hk <;> rw [hk] at hm <;> exact Nat.lt_of_lt_of_le hm (by decide)
    have fin : ∀ k, k = 2 ∨ k = 3 → ∀ m, m < 1 <<< (k + 3) → (fields k m).length ≤ 4 → m ≠ 0 →
        m ∈ (groups k).drop 1 ∧ fields k m ≠ [] := by
      intro k hk; rcases hk with rfl | rfl <;> decide +kernel
    obtain ⟨hmem, hne⟩ := fin _ hk m hm hs hm0
    exact group_sound hk hpr (List.all_eq_true.mp hop) hf hW hm64 hs hne hi hl (List.all_eq_true.mp hg m hmem)

end

end OMA.Reid.M2.CaseCheck.Kernel

namespace OMA.NB
open OMA.Reid.M2.CaseCheck
open Finset Function

/-! ## Slots, end codes and states -/

def cols (s : ℕ) : List ℕ := (List.range 16).filter fun c => !Kernel.has c s
def sl (k s j : ℕ) : ℕ := if j < k + s then j else j + 1
def lb (k s J : ℕ) : ℕ := if J < k + s then J else J - 1
def cd (s c : ℕ) : ℕ := if c = 0 then 0 else if c ≤ 16 then 1 + (cols s).idxOf (c - 1) else c - 8
def dc (s d : ℕ) : ℕ := if d = 0 then 0 else if d ≤ 8 then 1 + (cols s)[d - 1]?.getD 0 else d + 8

theorem cd_dc : ∀ s < 4, ∀ d < 12, cd s (dc s d) = d ∧ (d ≤ 8 → dc s d ≤ 16) ∧
    (dc s d ≤ 16 → dc s d ≠ 0 → Kernel.has (dc s d - 1) s = false) := by decide +kernel

set_option synthInstance.maxSize 4096 in
theorem dc_cd : ∀ s < 4, ∀ c < 20, (c ≤ 16 → c ≠ 0 → Kernel.has (c - 1) s = false) →
    dc s (cd s c) = c ∧ (c ≤ 16 → cd s c ≤ 8) ∧ (c ≤ 16 → c ≠ 0 → 1 ≤ cd s c ∧ (cols s)[cd s c - 1]?.getD 0 = c - 1) := by
  decide +kernel

open Classical

theorem cd_big {s c : ℕ} (h : 17 ≤ c) : cd s c = c - 8 := by
  unfold cd; rw [if_neg (by omega), if_neg (by omega)]
theorem dc_big {s d : ℕ} (h : 9 ≤ d) : dc s d = d + 8 := by
  unfold dc; rw [if_neg (by omega), if_neg (by omega)]
theorem cd_zero (s : ℕ) : cd s 0 = 0 := rfl
theorem dc_zero (s : ℕ) : dc s 0 = 0 := rfl

theorem sl_ne (k s j : ℕ) : sl k s j ≠ k + s := by unfold sl; split <;> omega
theorem lb_sl (k s j : ℕ) : lb k s (sl k s j) = j := by unfold sl lb; split <;> (try split) <;> omega
theorem sl_lb {k s J : ℕ} (h : J ≠ k + s) : sl k s (lb k s J) = J := by
  unfold sl lb; split <;> (try split) <;> omega
theorem sl_lt {k s j : ℕ} (h : j < k + 3) : sl k s j < k + 4 := by unfold sl; split <;> omega
theorem lb_lt {k s J : ℕ} (hs : s < 4) (h : J < k + 4) (h' : J ≠ k + s) : lb k s J < k + 3 := by
  unfold lb; split <;> omega
theorem sl_small {k s j : ℕ} (h : j < k) : sl k s j = j := by unfold sl; rw [if_pos (by omega)]
theorem lb_small {k s j : ℕ} (h : j < k) : lb k s j = j := by unfold lb; rw [if_pos (by omega)]
theorem sl_ge {k s j : ℕ} (h : k ≤ j) : k ≤ sl k s j := by unfold sl; split <;> omega

/-- Pack `n` digits. -/
def stn (R : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + R * stn R n fun j => f (j + 1)

theorem slotVal_stn (k n : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < Kernel.stateRadix k) :
    ∀ j < n, Kernel.slotVal k (stn (Kernel.stateRadix k) n f) j = f j := by
  induction n generalizing f with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    have h := Kernel.addr_mod (hf 0 (by omega)) (stn (Kernel.stateRadix k) n fun j => f (j + 1))
    cases j with
    | zero => simpa [Kernel.slotVal, stn] using h.1
    | succ j =>
      rw [Kernel.slotVal_succ, stn, h.2]
      exact ih _ (fun i hi => hf (i + 1) (by omega)) j (by omega)

section Ctx
variable {k : ℕ}

/-- Value of a slot, by natural number. -/
def uN (u : Fin (k + 4) → Fin (k + 17)) (n : ℕ) : ℕ := if h : n < k + 4 then (u ⟨n, h⟩).1 else 0

theorem uN_val (u : Fin (k + 4) → Fin (k + 17)) (j : Fin (k + 4)) : uN u j.1 = (u j).1 := by
  simp [uN]
theorem uN_lt (u : Fin (k + 4) → Fin (k + 17)) (n : ℕ) : uN u n < k + 17 := by
  unfold uN; split <;> omega
theorem uN_cast (u : Fin (k + 4) → Fin (k + 17)) {n : ℕ} (h : n < k + 4) :
    (u (Fin.ofNat (k + 4) n)).1 = uN u n := by
  rw [← uN_val, show (Fin.ofNat (k + 4) n).1 = n % (k + 4) from rfl, Nat.mod_eq_of_lt h]

/-- The state number of a slot vector. -/
def St (s : ℕ) (u : Fin (k + 4) → Fin (k + 17)) : ℕ :=
  stn (Kernel.stateRadix k) (k + 3) fun j => cd s (uN u (sl k s j))

/-- The slot vectors that can occur. -/
structure Val (s : ℕ) (u : Fin (k + 4) → Fin (k + 17)) : Prop where
  dum : uN u (k + s) = 0
  card : #{j | u j ≠ 0} ≤ 4
  col : ∀ j, uN u j ≤ 16 → uN u j ≠ 0 → Kernel.has (uN u j - 1) s = false
  inj : ∀ i j, i < k + 4 → j < k + 4 → 17 ≤ uN u i → uN u i = uN u j → i = j
  own : ∀ i, i < k + 4 → 17 ≤ uN u i → uN u i ≠ 17 + i → uN u (uN u i - 17) = 0

variable (hk : k = 2 ∨ k = 3) {s : ℕ} (hs : s < 4)
include hk hs

theorem cd_lt {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u) (n : ℕ) :
    cd s (uN u n) < Kernel.stateRadix k := by
  have h := uN_lt u n
  unfold Kernel.stateRadix
  by_cases h' : uN u n ≤ 16
  · have := (dc_cd s hs (uN u n) (by omega) (hu.col n)).2.1 h'; omega
  · rw [cd_big (by omega)]; omega

theorem dc_cd_u {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u) (n : ℕ) : dc s (cd s (uN u n)) = uN u n :=
  (dc_cd s hs _ (by have := uN_lt u n; omega) (hu.col n)).1

theorem cd_eq_zero {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u) (n : ℕ) :
    cd s (uN u n) = 0 ↔ uN u n = 0 := by
  constructor
  · intro h; have := dc_cd_u hk hs hu n; rw [h] at this; exact this.symm
  · intro h; rw [h]; rfl

theorem slot_St {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u) {j : ℕ} (hj : j < k + 3) :
    Kernel.slotVal k (St s u) j = cd s (uN u (sl k s j)) :=
  slotVal_stn k _ _ (fun _ _ => cd_lt hk hs hu _) j hj

omit hs in
theorem occ_lt (t : ℕ) : Kernel.occupiedMask k t < 2 ^ (k + 3) := by
  have key (p : ℕ → Bool) (L : List ℕ) :
      L.foldr (fun j m => if p j then m else m + Kernel.bit j) 0 ≤ (L.map Kernel.bit).sum := by
    induction L with
    | nil => simp
    | cons x L ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons]; split <;> omega
  have := key (fun j => Kernel.slotVal k t j == 0) (Kernel.labelsOf k)
  refine lt_of_le_of_lt this ?_
  rcases hk with rfl | rfl <;> decide

omit hs in
theorem has_occ (t : ℕ) {j : ℕ} (hj : j < k + 3) :
    Kernel.has (Kernel.occupiedMask k t) j = true ↔ Kernel.slotVal k t j ≠ 0 := by
  rw [(Kernel.mask_spec hk t).2 j hj]; simp

omit hk hs in
theorem mask_ext {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : ∀ j < n, Kernel.has a j = Kernel.has b j) : a = b := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < n
  · rw [← Kernel.has_eq, ← Kernel.has_eq, h j hj]
  · have hp : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

omit hs in
theorem occ_eq_iff (t t' : ℕ) : Kernel.occupiedMask k t = Kernel.occupiedMask k t' ↔
    ∀ j < k + 3, (Kernel.slotVal k t j = 0 ↔ Kernel.slotVal k t' j = 0) := by
  constructor
  · intro h j hj
    have h1 := has_occ hk t hj
    have h2 := has_occ hk t' hj
    rw [h] at h1; tauto
  · intro h
    refine mask_ext (occ_lt hk t) (occ_lt hk t') fun j hj => ?_
    rw [Bool.eq_iff_iff, has_occ hk t hj, has_occ hk t' hj, not_iff_not]; exact h j hj

omit hk hs in
theorem address_inj {t t' : ℕ} {js : List ℕ} (h : Kernel.address k t js = Kernel.address k t' js) :
    ∀ j ∈ js, Kernel.slotVal k t j - 1 = Kernel.slotVal k t' j - 1 := by
  induction js with
  | nil => simp
  | cons x js ih =>
    have e (t : ℕ) : Kernel.address k t (x :: js) =
      Kernel.slotVal k t x - 1 + Kernel.endCount k * Kernel.address k t js := rfl
    have h1 := Kernel.addr_mod (Kernel.slot_digit k t x) (Kernel.address k t js)
    have h2 := Kernel.addr_mod (Kernel.slot_digit k t' x) (Kernel.address k t' js)
    rw [e, e] at h
    rw [h] at h1
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h1.1.symm.trans h2.1
    · exact ih (h1.2.symm.trans h2.2) j hj

omit hk hs in
theorem address_congr {t t' : ℕ} {js : List ℕ} (h : ∀ j ∈ js, Kernel.slotVal k t j = Kernel.slotVal k t' j) :
    Kernel.address k t js = Kernel.address k t' js := by
  induction js with
  | nil => rfl
  | cons x js ih =>
    show Kernel.slotVal k t x - 1 + _ * Kernel.address k t js = Kernel.slotVal k t' x - 1 + _ * Kernel.address k t' js
    rw [h x (by simp), ih fun j hj => h j (by simp [hj])]

omit hs in
/-- States with the same mask and address have the same digits. -/
theorem state_ext {t t' : ℕ} (hm : Kernel.occupiedMask k t = Kernel.occupiedMask k t')
    (ha : Kernel.address k t (Kernel.fields k (Kernel.occupiedMask k t)) =
      Kernel.address k t' (Kernel.fields k (Kernel.occupiedMask k t))) :
    ∀ j < k + 3, Kernel.slotVal k t j = Kernel.slotVal k t' j := by
  intro j hj
  have h1 := (occ_eq_iff hk t t').1 hm j hj
  by_cases h0 : Kernel.slotVal k t j = 0
  · rw [h0, h1.1 h0]
  · have := address_inj ha j (Kernel.mem_fields.2 ⟨hj, (has_occ hk t hj).2 h0⟩)
    have : Kernel.slotVal k t' j ≠ 0 := fun h => h0 (h1.2 h)
    omega

/-- Mask, live labels and address of a slot vector. -/
abbrev Mk (s : ℕ) (u : Fin (k + 4) → Fin (k + 17)) : ℕ := Kernel.occupiedMask k (St s u)
abbrev Js (s : ℕ) (u : Fin (k + 4) → Fin (k + 17)) : List ℕ := Kernel.fields k (Mk s u)
abbrev Ad (s : ℕ) (u : Fin (k + 4) → Fin (k + 17)) : ℕ := Kernel.address k (St s u) (Js s u)

theorem mem_Js {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u) {j : ℕ} :
    j ∈ Js s u ↔ j < k + 3 ∧ uN u (sl k s j) ≠ 0 := by
  rw [Kernel.mem_fields]
  constructor
  · rintro ⟨h, h'⟩
    rw [has_occ hk _ h, slot_St hk hs hu h, Ne, cd_eq_zero hk hs hu] at h'; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, ?_⟩
    rw [has_occ hk _ h, slot_St hk hs hu h, Ne, cd_eq_zero hk hs hu]; exact h'

omit hk hs in
theorem ne_zero_iff (u : Fin (k + 4) → Fin (k + 17)) (j : Fin (k + 4)) : u j ≠ 0 ↔ uN u j.1 ≠ 0 := by
  rw [uN_val, Ne, Fin.ext_iff]; rfl

/-- Live slots are the images of the live labels. -/
theorem card_live {u : Fin (k + 4) → Fin (k + 17)} (hd : uN u (k + s) = 0) {js : List ℕ} (hn : js.Nodup)
    (hj : ∀ j, j ∈ js ↔ j < k + 3 ∧ uN u (sl k s j) ≠ 0) (P : ℕ → Prop) (Q : ℕ → Bool)
    (hPQ : ∀ j < k + 3, (P (sl k s j) ↔ Q j = true)) :
    #{j : Fin (k + 4) | P j.1 ∧ u j ≠ 0} = (js.filter Q).length := by
  rw [← List.toFinset_card_of_nodup (hn.filter _)]
  refine Finset.card_bij (fun j _ => lb k s j.1) ?_ ?_ ?_
  · intro j h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_zero_iff] at h
    have hne : j.1 ≠ k + s := fun e => h.2 (e ▸ hd)
    have h3 := lb_lt hs j.2 hne
    rw [List.mem_toFinset, List.mem_filter, hj, ← hPQ _ h3, sl_lb hne]
    exact ⟨⟨h3, h.2⟩, h.1⟩
  · intro i hi j hj' h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_zero_iff] at hi hj'
    have h1 : i.1 ≠ k + s := fun e => hi.2 (e ▸ hd)
    have h2 : j.1 ≠ k + s := fun e => hj'.2 (e ▸ hd)
    exact Fin.ext (by rw [← sl_lb h1, ← sl_lb h2]; exact congrArg _ h)
  · intro j h
    rw [List.mem_toFinset, List.mem_filter, hj] at h
    refine ⟨⟨sl k s j, sl_lt h.1.1⟩, ?_, lb_sl _ _ _⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_zero_iff]
    exact ⟨(hPQ j h.1.1).2 h.2, h.1.2⟩

theorem Js_length {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u) : (Js s u).length ≤ 4 := by
  have h := card_live hk hs hu.dum (Kernel.fields_nodup k _) (fun j => mem_Js hk hs hu)
    (fun _ => True) (fun _ => true) (fun _ _ => by simp)
  have h2 := hu.card
  simp only [true_and] at h
  rw [List.filter_true] at h
  rw [← h]; exact h2

omit hk hs in
theorem legal_aux (m t : ℕ) (js : List ℕ) (used : ℕ) (hn : js.Nodup)
    (h1 : ∀ j ∈ js, Kernel.slotVal k t j ≤ 8 ∨ Kernel.slotVal k t j = 9 + j ∨
      Kernel.has m (Kernel.slotVal k t j - 9) = false)
    (h2 : ∀ i ∈ js, ∀ j ∈ js, 9 ≤ Kernel.slotVal k t i → Kernel.slotVal k t i = Kernel.slotVal k t j → i = j)
    (h3 : ∀ j ∈ js, 9 ≤ Kernel.slotVal k t j → Kernel.has used (Kernel.slotVal k t j - 9) = false) :
    Kernel.legal k m js used (Kernel.address k t js) = true := by
  induction js generalizing used with
  | nil => rfl
  | cons x js ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    have hm := Kernel.addr_mod (Kernel.slot_digit k t x) (Kernel.address k t js)
    show (Kernel.permits m used x ((Kernel.slotVal k t x - 1 + _ * Kernel.address k t js) % _) &&
      Kernel.legal k m js (Kernel.reserve used ((Kernel.slotVal k t x - 1 + _ * Kernel.address k t js) % _))
        ((Kernel.slotVal k t x - 1 + _ * Kernel.address k t js) / _)) = true
    rw [hm.1, hm.2, Bool.and_eq_true]
    have a1 := h1 x (by simp)
    have a3 := h3 x (by simp)
    constructor
    · unfold Kernel.permits
      by_cases h8 : Kernel.slotVal k t x ≤ 8
      · have : Kernel.slotVal k t x - 1 < 8 := by omega
        simp [this]
      · have e : Kernel.slotVal k t x - 1 - 8 = Kernel.slotVal k t x - 9 := by omega
        rw [e, a3 (by omega)]
        rcases a1 with a1 | a1 | a1
        · omega
        · have : Kernel.slotVal k t x - 1 = 8 + x := by omega
          simp [this]
        · simp [a1]
    · refine ih _ hn (fun j hj => h1 j (by simp [hj])) (fun i hi j hj => h2 i (by simp [hi]) j (by simp [hj])) ?_
      intro j hj h9
      unfold Kernel.reserve
      have hj3 := h3 j (by simp [hj]) h9
      split
      · exact hj3
      · rw [Kernel.has_or, hj3, Bool.false_or, beq_eq_false_iff_ne]
        intro e
        have := h2 x (by simp) j (by simp [hj]) (by omega) (by omega)
        exact hx (this ▸ hj)

theorem legal_St {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u) :
    Kernel.legal k (Mk s u) (Js s u) 0 (Ad s u) = true := by
  refine legal_aux _ _ _ _ (Kernel.fields_nodup _ _) ?_ ?_ fun j _ _ => Kernel.has_zero _
  · intro j hj
    obtain ⟨h1, h2⟩ := (mem_Js hk hs hu).1 hj
    rw [slot_St hk hs hu h1]
    have hlt := uN_lt u (sl k s j)
    by_cases h16 : uN u (sl k s j) ≤ 16
    · exact Or.inl ((dc_cd s hs _ (by omega) (hu.col _)).2.1 h16)
    · rw [cd_big (by omega)]
      by_cases ho : uN u (sl k s j) = 17 + sl k s j
      · right; left
        have : j < k := by by_contra h; have := sl_ge (s := s) (not_lt.1 h); omega
        rw [sl_small this] at ho ⊢; omega
      · right; right
        have := hu.own _ (sl_lt h1) (by omega) ho
        have e : uN u (sl k s j) - 8 - 9 = uN u (sl k s j) - 17 := by omega
        rw [e]
        have hlt' : uN u (sl k s j) - 17 < k := by omega
        rw [Bool.eq_false_iff, Ne, has_occ hk _ (by omega), slot_St hk hs hu (by omega), sl_small hlt', this]
        simp [cd_zero]
  · intro i hi j hj h9 he
    obtain ⟨hi1, hi2⟩ := (mem_Js hk hs hu).1 hi
    obtain ⟨hj1, hj2⟩ := (mem_Js hk hs hu).1 hj
    rw [slot_St hk hs hu hi1] at h9 he
    rw [slot_St hk hs hu hj1] at he
    have hv : uN u (sl k s i) = uN u (sl k s j) := by
      rw [← dc_cd_u hk hs hu (sl k s i), ← dc_cd_u hk hs hu (sl k s j), he]
    have h17 : 17 ≤ uN u (sl k s i) := by
      by_contra h
      have := (dc_cd s hs (uN u (sl k s i)) (by omega) (hu.col _)).2.1 (by omega); omega
    have := hu.inj _ _ (sl_lt hi1) (sl_lt hj1) h17 hv
    rw [← lb_sl k s i, ← lb_sl k s j, this]

theorem legalRow_St {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u) :
    Kernel.LegalRow k (Mk s u) (Ad s u) :=
  ⟨by rw [Nat.one_shiftLeft]; exact occ_lt hk _, Js_length hk hs hu, Kernel.address_lt _ _ _, legal_St hk hs hu⟩

end Ctx
end OMA.NB

namespace OMA.NB
open OMA.Reid.M2.CaseCheck
open Classical Finset Function

/-! ## Three-way sums -/

/-- `a` for the empty list, `f p` for a singleton, zero otherwise. -/
def mt {α : Type*} (L : List α) (a : ℤ) (f : α → ℤ) : ℤ :=
  match L with
  | [] => a
  | [p] => f p
  | _ => 0

theorem mt_perm {α : Type*} {L L' : List α} (h : L.Perm L') (a : ℤ) (f : α → ℤ) : mt L a f = mt L' a f := by
  have hl := h.length_eq
  rcases L with _ | ⟨x, _ | ⟨y, L⟩⟩ <;> rcases L' with _ | ⟨x', _ | ⟨y', L'⟩⟩ <;>
    first
    | rfl
    | (exfalso; simp at hl; done)
    | (have := List.perm_singleton.mp h; rw [this])

theorem mt_map {α β : Type*} (φ : α → β) (L : List α) (a : ℤ) (f : β → ℤ) :
    mt (L.map φ) a f = mt L a fun x => f (φ x) := by
  rcases L with _ | ⟨x, _ | ⟨y, L⟩⟩ <;> rfl

theorem mt_congr {α : Type*} {L : List α} {a b : ℤ} {f g : α → ℤ} (h0 : L = [] → a = b)
    (h : ∀ x ∈ L, f x = g x) : mt L a f = mt L b g := by
  rcases L with _ | ⟨x, _ | ⟨y, L⟩⟩
  · exact h0 rfl
  · exact h x (by simp)
  · rfl

theorem mt_app {α β : Type*} (M : List α) (B : List β) (ψ : β → α) (A : ℤ) (V V' : α → ℤ) (l : β → ℤ)
    (h1 : ∀ e ∈ M, V e = V' e) (h2 : ∀ z ∈ B, V (ψ z) = -l z) :
    mt (M ++ B.map ψ) A V = mt M (A * mt B 1 (fun _ => 0) - mt B 0 l) fun e => V' e * mt B 1 fun _ => 0 := by
  rcases M with _ | ⟨x, _ | ⟨y, M⟩⟩ <;> rcases B with _ | ⟨x', _ | ⟨y', B⟩⟩ <;>
    simp_all [mt]

/-! ## Masks and losses -/

theorem has_fold (n : ℕ) (p : ℕ → Bool) : ∀ j < n,
    Kernel.has ((List.range n).foldr (fun e s => if p e then s + Kernel.bit e else s) 0) j = p j := by
  have shift (p : ℕ → Bool) (L : List ℕ) :
      (L.map (· + 1)).foldr (fun e s => if p e then s + Kernel.bit e else s) 0 =
        2 * L.foldr (fun e s => if p (e + 1) then s + Kernel.bit e else s) 0 := by
    induction L with
    | nil => rfl
    | cons j js ih =>
      have hb : Kernel.bit (j + 1) = 2 * Kernel.bit j := by
        simp [Kernel.bit, Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_comm]
      simp only [List.map_cons, List.foldr_cons, ih]
      split_ifs <;> simp [hb, Nat.mul_add]
  induction n generalizing p with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rw [List.range_succ_eq_map, List.foldr_cons]
    have e := shift p (List.range n)
    rw [show (List.range n).map Nat.succ = (List.range n).map (· + 1) from rfl, e]
    have hb : Kernel.bit 0 = 1 := rfl
    cases j with
    | zero =>
      rw [Kernel.has_eq]
      cases hp0 : p 0
      · simp [Nat.testBit_zero]
      · simp [hb, Nat.testBit_zero]
    | succ j =>
      have h := ih (fun i => p (i + 1)) j (by omega)
      rw [Kernel.has_eq] at h ⊢
      cases hp0 : p 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]; exact h
      · simp only [↓reduceIte, hb]
        rw [Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2), show 1 / 2 = 0 from rfl, Nat.add_zero]; exact h

theorem has_endMask (k : ℕ) (p : ℕ → Bool) {e : ℕ} (he : e < Kernel.endCount k) :
    Kernel.has (Kernel.endMask k p) e = p e := has_fold _ p e he

theorem nodup_eraseDups (l : List ℕ) : l.eraseDups.Nodup := by
  have go : ∀ as bs : List ℕ, bs.Nodup → (List.eraseDupsBy.loop (· == ·) as bs).Nodup := by
    intro as
    induction as with
    | nil => intro bs h; simpa [List.eraseDupsBy.loop] using h
    | cons a as ih =>
      intro bs h
      unfold List.eraseDupsBy.loop
      split
      · exact ih bs h
      · rename_i hc
        refine ih _ (List.nodup_cons.2 ⟨fun hm => ?_, h⟩)
        simp at hc
        exact hc a hm rfl
  exact go l [] List.nodup_nil

theorem letA_eq (q : Kernel.NamedWitness) (h : ℕ) {e : ℕ} (he : e < Kernel.endCount q.names.length) :
    Kernel.letA q h e = if Kernel.wins q h e = true then 0 else 1 := by
  unfold Kernel.letA Kernel.allowed
  rw [has_endMask _ _ he]
  cases Kernel.wins q h e <;> rfl

theorem sum_pick (v : ℕ) (L : List ℕ) (hn : L.Nodup) (hv : v ≠ 0 → v ∈ L) :
    (L.map fun w => w * if (v == w) = true then 1 else 0).sum = v := by
  induction L with
  | nil => by_contra h; exact absurd (hv (fun e => h (by simp [e]))) (by simp)
  | cons x L ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.sum_cons]
    by_cases e : v = x
    · subst e
      have : (L.map fun w => w * if (v == w) = true then 1 else 0).sum = 0 := by
        refine Kernel.sum_eq_zero fun y hy => ?_
        have : v ≠ y := fun e => h1 (e ▸ hy)
        simp [this]
      rw [this]; simp
    · rw [ih h2 fun h => (List.mem_cons.mp (hv h)).resolve_left e]; simp [e]

theorem letL_eq (q : Kernel.NamedWitness) (h : ℕ) {e : ℕ} (he : e < Kernel.endCount q.names.length) :
    Kernel.letL q h e = Kernel.loss q h e := by
  unfold Kernel.letL Kernel.losses
  rw [List.map_map]
  simp only [Function.comp_def, has_endMask _ _ he]
  refine sum_pick _ _ ((nodup_eraseDups _).filter _) fun hv => ?_
  rw [List.mem_filter, List.mem_eraseDups, List.mem_map]
  exact ⟨⟨e, List.mem_range.2 he, rfl⟩, by simpa using hv⟩

/-- The letter products along an address, by the list of failing slots. -/
theorem PAB {k : ℕ} (a l : ℕ → ℕ → ℕ) (B : ℕ → ℕ → Bool) (ls : ℕ → ℕ → ℕ) (f : ℕ → ℕ) (t : ℕ)
    (ha : ∀ h e, e < Kernel.endCount k → a h e = if B h e = true then 0 else 1)
    (hl : ∀ h e, e < Kernel.endCount k → l h e = ls h e) (h0 : ∀ h e, B h e = false → ls h e = 0) :
    ∀ js ds : List ℕ, ds.length = js.length →
    ((Kernel.PA (Kernel.endCount k) a (ds.map f) (Kernel.address k t js) : ℕ) : ℤ) =
      mt ((js.zip ds).filter fun z => B (f z.2) (Kernel.slotVal k t z.1 - 1)) 1 (fun _ => 0) ∧
    ((Kernel.PB (Kernel.endCount k) a l (ds.map f) (Kernel.address k t js) : ℕ) : ℤ) =
      mt ((js.zip ds).filter fun z => B (f z.2) (Kernel.slotVal k t z.1 - 1)) 0
        (fun z => (ls (f z.2) (Kernel.slotVal k t z.1 - 1) : ℤ)) := by
  intro js
  induction js with
  | nil => intro ds h; obtain rfl := List.eq_nil_of_length_eq_zero h; exact ⟨rfl, rfl⟩
  | cons j js ih =>
    intro ds h
    cases ds with
    | nil => simp at h
    | cons d ds =>
      obtain ⟨i1, i2⟩ := ih ds (by simpa using h)
      have hd := Kernel.slot_digit k t j
      have hm := Kernel.addr_mod hd (Kernel.address k t js)
      have e : Kernel.address k t (j :: js) =
        Kernel.slotVal k t j - 1 + Kernel.endCount k * Kernel.address k t js := rfl
      rw [e, List.map_cons, Kernel.PA, Kernel.PB, hm.1, hm.2, ha _ _ hd, hl _ _ hd, List.zip_cons_cons,
        List.filter_cons]
      generalize hF : (js.zip ds).filter (fun z => B (f z.2) (Kernel.slotVal k t z.1 - 1)) = F at i1 i2 ⊢
      cases hB : B (f d) (Kernel.slotVal k t j - 1)
      · rw [h0 _ _ hB]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, zero_add]
        exact ⟨i1, i2⟩
      · simp only [↓reduceIte, zero_mul, add_zero, Nat.cast_mul, i1]
        rcases F with _ | ⟨x, _ | ⟨y, F⟩⟩ <;> simp [mt]

/-! ## Words -/

/-- Heads as elements of `Fin 5`. -/
def c5 (x : ℕ) : Fin 5 := Fin.ofNat 5 x
def toF (xs : List ℕ) : List (Fin 5) := xs.map c5
def cp (e : ℕ × ℕ) : Fin 5 × Fin 5 := (c5 e.1, c5 e.2)

theorem c5_val {x : ℕ} (h : x < 5) : (c5 x).1 = x := Nat.mod_eq_of_lt h
theorem c5_self (x : Fin 5) : c5 x.1 = x := Fin.ext (c5_val x.2)

theorem words_facts : ∀ xs ∈ Kernel.words, xs.Nodup ∧ (∀ x ∈ xs, x < 5) ∧
    (Kernel.links xs).map Prod.fst = xs ∧
    (∀ e ∈ Kernel.links xs, (Kernel.links xs).lookup e.1 = some e.2 ∧ e.1 < 5 ∧ e.2 < 5) ∧
    (xs.length = 1 ∨ ∀ e ∈ Kernel.links xs, e.1 ≠ e.2) ∧ (Kernel.links xs).Nodup := by decide +kernel

theorem words_fin : ∀ xs ∈ Kernel.words, (toF xs).Nodup ∧ toF xs ≠ [] ∧ (∀ z ∈ toF xs, (toF xs).headD 0 ≤ z) ∧
    (toF xs).zip ((toF xs).rotate 1) = (Kernel.links xs).map cp ∧ ((Kernel.links xs).map cp).Nodup := by
  decide +kernel

theorem words_toF_nodup : (Kernel.words.map toF).Nodup := by decide +kernel

theorem mem_ext : ∀ (m : ℕ) (av l : List ℕ), av.Nodup → l.Nodup → l.length ≤ m → (∀ x ∈ l, x ∈ av) →
    l ∈ Kernel.extensions m av
  | 0, av, l, _, _, h, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h); simp [Kernel.extensions]
  | m + 1, av, [], _, _, _, _ => by simp [Kernel.extensions]
  | m + 1, av, h :: t, hav, hn, hl, hm => by
    simp only [Kernel.extensions, List.mem_cons, List.mem_flatMap, List.mem_map]
    right
    refine ⟨h, hm h List.mem_cons_self, t, mem_ext m (av.erase h) t (hav.erase h) (List.nodup_cons.1 hn).2
      (by simp at hl; omega) fun x hx => ?_, rfl⟩
    have hne : x ≠ h := fun e => (List.nodup_cons.1 hn).1 (e ▸ hx)
    exact (List.mem_erase_of_ne hne).2 (hm x (List.mem_cons_of_mem _ hx))

theorem mem_words {l : List (Fin 5)} (hn : l.Nodup) (hne : l ≠ []) (hm : ∀ z ∈ l, l.headD 0 ≤ z) :
    l ∈ Kernel.words.map toF := by
  rw [List.mem_map]
  refine ⟨l.map Fin.val, ?_, ?_⟩
  · cases l with
    | nil => exact absurd rfl hne
    | cons h t =>
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
      have hlen : (h :: t).length ≤ 5 := by
        have := hn.length_le_card; simpa using this
      rw [List.map_cons, Kernel.words, List.mem_flatMap]
      refine ⟨h.1, by have := h.2; simp; omega, List.mem_map.2 ⟨t.map Fin.val, ?_, rfl⟩⟩
      refine mem_ext 4 _ _ (List.Nodup.filter _ (by decide)) (n2.map Fin.val_injective)
        (by simp at hlen ⊢; omega) fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have h1 : h ≤ y := hm y (by simp [hy])
      have h2 : h ≠ y := fun e => n1 (e ▸ hy)
      have h3 : h.1 < y.1 := lt_of_le_of_ne h1 fun e => h2 (Fin.ext e)
      have := y.2
      simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      exact ⟨by omega, h3⟩
  · rw [toF, List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun x _ => c5_self x

/-- A sum over cyclic words is a sum over the word list. -/
theorem sum_words (W : Finset (List (Fin 5))) (P : List (Fin 5) → Prop)
    (hW : ∀ l, l ∈ W ↔ (l.Nodup ∧ l ≠ [] ∧ ∀ z ∈ l, l.headD 0 ≤ z) ∧ P l) (F : List (Fin 5) → ℤ) :
    ∑ l ∈ W, F l = (Kernel.words.map fun xs => if P (toF xs) then F (toF xs) else 0).sum := by
  have : W = (Kernel.words.map toF).toFinset.filter P := by
    ext l
    rw [hW, Finset.mem_filter, List.mem_toFinset]
    refine and_congr_left fun _ => ⟨fun h => mem_words h.1 h.2.1 h.2.2, fun h => ?_⟩
    obtain ⟨xs, hx, rfl⟩ := List.mem_map.1 h
    have := words_fin xs hx
    exact ⟨this.1, this.2.1, this.2.2.1⟩
  rw [this, Finset.sum_filter, List.sum_toFinset _ words_toF_nodup, List.map_map]
  rfl

/-! ## The word terms of the verifier -/

theorem scalar_append (k : ℕ) (xs ys : List Kernel.Piece) (i : ℕ) :
    Kernel.scalar k (xs ++ ys) i = Kernel.scalar k xs i + Kernel.scalar k ys i := by
  unfold Kernel.scalar; rw [Kernel.total_append, Kernel.total_append]; push_cast; ring

theorem scalar_flatMap {α : Type} (k : ℕ) (f : α → List Kernel.Piece) (xs : List α) (i : ℕ) :
    Kernel.scalar k (xs.flatMap f) i = (xs.map fun x => Kernel.scalar k (f x) i).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, scalar_append, ih, List.map_cons, List.sum_cons]

def nx (xs : List ℕ) (h : ℕ) : ℕ := ((Kernel.links xs).lookup h).getD 4

def inside (ds xs : List ℕ) : List (ℕ × ℕ) := (Kernel.links xs).filter fun e => !ds.contains e.1

theorem kword (q : Kernel.NamedWitness) (ds xs : List ℕ) (cr i : ℕ) (hsub : ds.all (xs.contains ·) = true) :
    Kernel.scalar q.names.length (Kernel.fromWord q ds cr xs) i =
      mt ((inside ds xs).filter fun e => !(Kernel.edgesOf q.kind).contains e)
        (((cr + ((inside ds xs).map fun e => Kernel.wt q ((Kernel.edgesOf q.kind).idxOf e)).sum : ℕ) : ℤ) *
          (Kernel.WA q (ds.map (nx xs)) i : ℕ) - (Kernel.WB q (ds.map (nx xs)) i : ℕ))
        fun e => -(Kernel.wt q ((Kernel.edgesOf q.kind).idxOf e.swap) : ℤ) * (Kernel.WA q (ds.map (nx xs)) i : ℕ) := by
  unfold Kernel.scalar Kernel.fromWord
  simp only [hsub, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hb := Kernel.hits_losses q (ds.map (nx xs)) i
  change ((Kernel.total _ _ (match (inside ds xs).filter fun e => !(Kernel.edgesOf q.kind).contains e with
    | [] => _ | [e] => _ | _ => _) i : ℕ) : ℤ) - (Kernel.total _ _ (match (inside ds xs).filter fun e =>
      !(Kernel.edgesOf q.kind).contains e with | [] => _ | [e] => _ | _ => _) i : ℕ) = _
  generalize (inside ds xs).filter (fun e => !(Kernel.edgesOf q.kind).contains e) = M
  rcases M with _ | ⟨e, _ | ⟨e', M⟩⟩
  · simp only [Kernel.total_append, Kernel.total_flatMap, Kernel.total_box, Kernel.hits_allowed, mt]
    have hb' : ((List.map (fun h => ((Kernel.links xs).lookup h).getD 4) ds).zipIdx.map fun x =>
        ((Kernel.losses q x.1).map fun y => y.1 * Kernel.hits q.names.length
          (((List.map (fun h => ((Kernel.links xs).lookup h).getD 4) ds).map (Kernel.allowed q)).set x.2 y.2) i).sum).sum
        = Kernel.WB q (ds.map (nx xs)) i := hb
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Kernel.sum_zero, hb', Nat.add_zero, Nat.zero_add]
    push_cast
    rfl
  · simp only [Kernel.total_box, Kernel.hits_allowed, mt, Bool.false_eq_true, ↓reduceIte]
    push_cast
    rw [zero_sub, neg_mul]; rfl
  · rfl

theorem kword_none (q : Kernel.NamedWitness) (ds xs : List ℕ) (cr i : ℕ) (hsub : ds.all (xs.contains ·) = false) :
    Kernel.scalar q.names.length (Kernel.fromWord q ds cr xs) i = 0 := by
  unfold Kernel.fromWord; rw [hsub]; rfl

/-- The steps out of departing heads, in slot order. -/
theorem links_perm {xs : List ℕ} (hx : xs ∈ Kernel.words) {js ds : List ℕ} (hlen : ds.length = js.length)
    (hn : ds.Nodup) (hsub : ∀ d ∈ ds, d ∈ xs) :
    (Kernel.links xs).Perm (inside ds xs ++ (js.zip ds).map fun z => (z.2, nx xs z.2)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := words_facts xs hx
  refine (List.filter_append_perm (fun e => !ds.contains e.1) (Kernel.links xs)).symm.trans ?_
  refine List.Perm.append_left _ ?_
  have e : (js.zip ds).map (fun z => (z.2, nx xs z.2)) = ds.map fun h => (h, nx xs h) := by
    conv_rhs => rw [← List.map_snd_zip (l₁ := js) (l₂ := ds) (by omega)]
    rw [List.map_map]; rfl
  rw [e, List.perm_ext_iff_of_nodup (h6.filter _) (hn.map fun a b h => congrArg Prod.fst h)]
  intro p
  simp only [List.mem_filter, Bool.not_not, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨p.1, b, by unfold nx; rw [(h4 p a).1]; rfl⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨?_, hd⟩
    have : d ∈ (Kernel.links xs).map Prod.fst := h3.symm ▸ hsub d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 this
    unfold nx; rw [(h4 p hp).1]; exact hp

end OMA.NB

namespace OMA.NB
open OMA.Reid.M2.CaseCheck
open Classical Finset Function

/-! ## Weights and assignments -/

/-- A witness for `k` names at special head `s` with column codes `cN`. -/
structure Ctx (k s : ℕ) (q : Kernel.NamedWitness) (cN : ℕ → ℕ) : Prop where
  hk : k = 2 ∨ k = 3
  hs : s < 4
  len : q.names.length = k
  sp : q.special = s
  nm : ∀ a, a < k → q.names[a]?.getD 0 = cN a
  lt : ∀ a, a < k → cN a < 16

/-- Slot `J` may leave through head `r`. -/
def okN (k s : ℕ) (cN : ℕ → ℕ) (J r : ℕ) : Prop :=
  J ≠ k + s ∧ r < 4 ∧ if J < k then Nat.testBit (cN J) r = true else J = k + r

/-- The weights in the coordinates of the finite statement. -/
noncomputable def wF (k s : ℕ) (q : Kernel.NamedWitness) (cN : ℕ → ℕ) (x : Fin 5) (y : ℕ) : ℕ :=
  if y < 5 then
    if (Kernel.edgesOf q.kind).contains (x.1, y) = true then Kernel.wt q ((Kernel.edgesOf q.kind).idxOf (x.1, y)) else 0
  else if okN k s cN (y - 5) x.1 then Kernel.depart q (lb k s (y - 5)) x.1 else 0

theorem oth_idx : ∀ s < 4, ∀ h < 4, h ≠ s →
    (Kernel.heads.filter (· != s)).idxOf h = if h < s then h else h - 1 := by decide +kernel
theorem oth_bit : ∀ s < 4, ∀ t < 3, ∀ r < 5,
    Kernel.has (((Kernel.heads.filter (· != s)).map Kernel.bit)[t]?.getD 0) r =
      decide (r = if t < s then t else t + 1) := by decide +kernel
theorem cols_len : ∀ s < 4, (cols s).length = 8 := by decide +kernel
theorem test_big : ∀ c < 16, Nat.testBit c 4 = false := by decide +kernel

variable {k s : ℕ} {q : Kernel.NamedWitness} {cN : ℕ → ℕ}

theorem Ctx.choices_iff (C : Ctx k s q cN) {j r : ℕ} (hj : j < k + 3) :
    r ∈ Kernel.choices q j ↔ okN k s cN (sl k s j) r := by
  have hr : r ∈ Kernel.heads ↔ r < 4 := by simp [Kernel.heads]; omega
  unfold Kernel.choices okN
  rw [List.mem_filter, hr]
  have h0 := sl_ne k s j
  by_cases hjk : j < k
  · rw [sl_small hjk, if_pos hjk]
    have : (Kernel.starts q)[j]? = q.names[j]? := by
      unfold Kernel.starts; rw [List.getElem?_append_left (by rw [C.len]; exact hjk)]
    rw [this, C.nm j hjk, Kernel.has_eq]
    have : j ≠ k + s := by omega
    tauto
  · have h1 := sl_ge (s := s) (not_lt.1 hjk)
    rw [if_neg (by omega)]
    have : (Kernel.starts q)[j]? = ((Kernel.heads.filter (· != s)).map Kernel.bit)[j - k]? := by
      unfold Kernel.starts Kernel.other
      rw [List.getElem?_append_right (by rw [C.len]; omega), C.len, C.sp]
    rw [this]
    constructor
    · rintro ⟨h2, h3⟩
      rw [oth_bit s C.hs _ (by omega) r (by omega), decide_eq_true_eq] at h3
      refine ⟨h0, h2, ?_⟩
      unfold sl; split_ifs at h3 ⊢ <;> omega
    · rintro ⟨_, h2, h3⟩
      refine ⟨h2, ?_⟩
      rw [oth_bit s C.hs _ (by omega) r (by omega), decide_eq_true_eq]
      unfold sl at h3; split_ifs at h3 ⊢ <;> omega

theorem mem_asg (q : Kernel.NamedWitness) : ∀ js ds : List ℕ, ds ∈ Kernel.assignments q js ↔
    ds.Nodup ∧ ds.length = js.length ∧ ∀ z ∈ js.zip ds, z.2 ∈ Kernel.choices q z.1
  | [], ds => by
    simp only [Kernel.assignments, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨_, h, _⟩; exact List.eq_nil_of_length_eq_zero h
  | j :: js, ds => by
    simp only [Kernel.assignments, List.mem_flatMap, List.mem_filter, List.mem_map]
    constructor
    · rintro ⟨h, hh, ds', ⟨hd, hc⟩, rfl⟩
      obtain ⟨a, b, c⟩ := (mem_asg q js ds').1 hd
      refine ⟨List.nodup_cons.2 ⟨by simpa using hc, a⟩, by simp [b], ?_⟩
      intro z hz
      rw [List.zip_cons_cons] at hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hh
      · exact c z hz
    · rintro ⟨a, b, c⟩
      rcases ds with _ | ⟨h, ds⟩
      · simp at b
      · obtain ⟨a1, a2⟩ := List.nodup_cons.1 a
        rw [List.zip_cons_cons] at c
        refine ⟨h, c (j, h) (by simp), ds, ⟨(mem_asg q js ds).2 ⟨a2, by simpa using b, fun z hz => c z (by simp [hz])⟩,
          by simpa using a1⟩, rfl⟩

theorem asg_nodup (q : Kernel.NamedWitness) : ∀ js : List ℕ, (Kernel.assignments q js).Nodup
  | [] => by simp [Kernel.assignments]
  | j :: js => by
    unfold Kernel.assignments
    rw [List.nodup_flatMap]
    refine ⟨fun h _ => ((asg_nodup q js).filter _).map fun a b hab => by simpa using hab, ?_⟩
    have hc : (Kernel.choices q j).Nodup := List.Nodup.filter _ (by decide)
    refine List.Pairwise.imp ?_ hc
    intro a b hab x hx hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨_, _, e⟩ := List.mem_map.1 hy
    exact hab (List.cons.inj e).1.symm

/-! ## Assignments as maps -/

/-- The slot (plus one) that leaves through each vertex of the core. -/
def sg (k s : ℕ) (js ds : List ℕ) (r : Fin 5) : Fin (k + 5) :=
  match (ds.zip js).lookup r.1 with
  | some j => Fin.ofNat (k + 5) (sl k s j + 1)
  | none => 0

theorem lookup_in : ∀ {js ds : List ℕ}, ds.Nodup → ∀ z ∈ js.zip ds, (ds.zip js).lookup z.2 = some z.1
  | [], _, _, z, hz => by simp at hz
  | _ :: _, [], _, z, hz => by simp at hz
  | j :: js, d :: ds, hn, z, hz => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rw [List.zip_cons_cons] at hz
    rw [List.zip_cons_cons, List.lookup_cons]
    rcases List.mem_cons.1 hz with rfl | hz
    · simp
    · have : z.2 ≠ d := fun e => h1 (e ▸ (List.of_mem_zip hz).2)
      rw [beq_eq_false_iff_ne.2 this]; exact lookup_in h2 z hz

theorem lookup_out : ∀ {js ds : List ℕ} {r : ℕ}, r ∉ ds → (ds.zip js).lookup r = none
  | [], ds, _, _ => by simp
  | _ :: _, [], _, _ => rfl
  | j :: js, d :: ds, r, h => by
    rw [List.zip_cons_cons, List.lookup_cons, beq_eq_false_iff_ne.2 fun e => h (by simp [e])]
    exact lookup_out fun e => h (by simp [e])

theorem sg_in {js ds : List ℕ} (hn : ds.Nodup) {z : ℕ × ℕ} (hz : z ∈ js.zip ds) (h1 : z.1 < k + 3)
    {r : Fin 5} (hr : r.1 = z.2) : (sg k s js ds r).1 = sl k s z.1 + 1 := by
  unfold sg
  rw [hr, lookup_in hn z hz]
  exact Nat.mod_eq_of_lt (by have := sl_lt (s := s) h1; omega)

theorem sg_out {js ds : List ℕ} {r : Fin 5} (hr : r.1 ∉ ds) : sg k s js ds r = 0 := by
  unfold sg; rw [lookup_out hr]

theorem zip_right : ∀ {js ds : List ℕ}, ds.length = js.length → ∀ d ∈ ds, ∃ j, (j, d) ∈ js.zip ds
  | [], ds, h, d, hd => by obtain rfl := List.eq_nil_of_length_eq_zero h; simp at hd
  | _ :: _, [], _, _, hd => by simp at hd
  | j :: js, x :: ds, h, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨j, by simp⟩
    · obtain ⟨i, hi⟩ := zip_right (js := js) (by simpa using h) d hd; exact ⟨i, by simp [hi]⟩

theorem zip_left : ∀ {js ds : List ℕ}, ds.length = js.length → ∀ j ∈ js, ∃ d, (j, d) ∈ js.zip ds
  | [], _, _, _, hd => by simp at hd
  | _ :: _, [], h, _, _ => by simp at h
  | i :: js, x :: ds, h, j, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨x, by simp⟩
    · obtain ⟨d, hi⟩ := zip_left (js := js) (ds := ds) (by simpa using h) j hd; exact ⟨d, by simp [hi]⟩

theorem zip_fun : ∀ {js ds : List ℕ}, js.Nodup → ∀ {j d d' : ℕ}, (j, d) ∈ js.zip ds → (j, d') ∈ js.zip ds → d = d'
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | i :: js, x :: ds, hn, j, d, d', h, h' => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    rw [List.zip_cons_cons, List.mem_cons] at h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · rw [Prod.mk.injEq] at h h'; exact h.2.trans h'.2.symm
    · rw [Prod.mk.injEq] at h; exact absurd (h.1 ▸ (List.of_mem_zip h').1) n1
    · rw [Prod.mk.injEq] at h'; exact absurd (h'.1 ▸ (List.of_mem_zip h).1) n1
    · exact zip_fun n2 h h'

theorem zip_ext : ∀ {js ds ds' : List ℕ}, js.Nodup → ds.length = js.length → ds'.length = js.length →
    (∀ z ∈ js.zip ds, z ∈ js.zip ds') → ds = ds'
  | [], ds, ds', _, h, h', _ => by
    rw [List.eq_nil_of_length_eq_zero h, List.eq_nil_of_length_eq_zero h']
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h, _ => by simp at h
  | j :: js, d :: ds, d' :: ds', hn, h, h', hz => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    have e : d = d' := zip_fun hn (hz (j, d) (by simp)) (by simp)
    refine congrArg₂ List.cons e (zip_ext n2 (by simpa using h) (by simpa using h') fun z m => ?_)
    have m' := hz z (by simp [m])
    rw [List.zip_cons_cons, List.mem_cons] at m'
    rcases m' with rfl | m'
    · exact absurd (List.of_mem_zip m).1 n1
    · exact m'

theorem zip_map_mem : ∀ {js : List ℕ} {g : ℕ → ℕ} {z : ℕ × ℕ}, z ∈ js.zip (js.map g) ↔ z.1 ∈ js ∧ z.2 = g z.1
  | [], _, _ => by simp
  | j :: js, g, z => by
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons, zip_map_mem, List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr h.1, h.2⟩
    · rintro ⟨h | h, h'⟩
      · left; exact Prod.ext h (h'.trans (by rw [h]))
      · exact Or.inr ⟨h, h'⟩

/-- A choice of slots for the vertices of the core that uses every live slot once. -/
def Cond (k s : ℕ) (cN : ℕ → ℕ) (u : Fin (k + 4) → Fin (k + 17)) (σ : Fin 5 → Fin (k + 5)) : Prop :=
  (∀ j : Fin (k + 4), #{r | σ r = j.succ} = if u j ≠ 0 then 1 else 0) ∧
    ∀ (r : Fin 5) (j : Fin (k + 4)), σ r = j.succ → okN k s cN j.1 r.1

theorem Ctx.sum_sg (C : Ctx k s q cN) {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u)
    (F : (Fin 5 → Fin (k + 5)) → ℤ) :
    (∑ σ : Fin 5 → Fin (k + 5), if Cond k s cN u σ then F σ else 0) =
      ((Kernel.assignments q (Js s u)).map fun ds => F (sg k s (Js s u) ds)).sum := by
  have hJ : ∀ {j}, j ∈ Js s u ↔ j < k + 3 ∧ uN u (sl k s j) ≠ 0 := mem_Js C.hk C.hs hu
  have hn : (Js s u).Nodup := Kernel.fields_nodup _ _
  generalize Js s u = js at hJ hn ⊢
  have live (J : Fin (k + 4)) (h : u J ≠ 0) : J.1 ≠ k + s ∧ lb k s J.1 ∈ js ∧ sl k s (lb k s J.1) = J.1 := by
    rw [ne_zero_iff] at h
    have h1 : J.1 ≠ k + s := fun e => h (e ▸ hu.dum)
    exact ⟨h1, hJ.2 ⟨lb_lt C.hs J.2 h1, by rw [sl_lb h1]; exact h⟩, sl_lb h1⟩
  have back {ds : List ℕ} (hd : ds ∈ Kernel.assignments q js) (r : Fin 5) (J : Fin (k + 4))
      (h : sg k s js ds r = J.succ) : ∃ j, (j, r.1) ∈ js.zip ds ∧ sl k s j = J.1 := by
    obtain ⟨d1, d2, d3⟩ := (mem_asg q js ds).1 hd
    by_cases hr : r.1 ∈ ds
    · obtain ⟨j, hj⟩ := zip_right d2 r.1 hr
      refine ⟨j, hj, ?_⟩
      have := sg_in (k := k) (s := s) d1 hj (hJ.1 (List.of_mem_zip hj).1).1 (r := r) rfl
      rw [h, Fin.val_succ] at this; exact Nat.succ.inj this.symm
    · rw [sg_out hr] at h; exact absurd h.symm (Fin.succ_ne_zero J)
  have lt5 {ds : List ℕ} (hd : ds ∈ Kernel.assignments q js) (d : ℕ) (h : d ∈ ds) : d < 5 := by
    have := (Kernel.assignments_spec q js ds hd).2.1 d h; omega
  rw [← Finset.sum_filter, ← List.sum_toFinset _ (asg_nodup q js)]
  symm
  refine Finset.sum_bij (fun ds _ => sg k s js ds) ?_ ?_ ?_ fun _ _ => rfl
  · intro ds hd
    rw [List.mem_toFinset] at hd
    obtain ⟨d1, d2, d3⟩ := (mem_asg q js ds).1 hd
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun J => ?_, fun r J h => ?_⟩
    · by_cases h0 : u J ≠ 0
      · rw [if_pos h0, Finset.card_eq_one]
        obtain ⟨_, h2, h3⟩ := live J h0
        obtain ⟨d, h4⟩ := zip_left d2 _ h2
        have h5 := lt5 hd d (List.of_mem_zip h4).2
        refine ⟨c5 d, ?_⟩
        ext r
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩
          obtain ⟨j, h6, h7⟩ := back hd r J h
          have : j = lb k s J.1 := by rw [← h7, lb_sl]
          subst this
          exact Fin.ext (by rw [c5_val h5]; exact zip_fun hn h6 h4)
        · rintro rfl
          refine ⟨Finset.mem_univ _, Fin.ext ?_⟩
          rw [sg_in d1 h4 (hJ.1 h2).1 (c5_val h5), h3, Fin.val_succ]
      · rw [if_neg h0, Finset.card_eq_zero]
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        obtain ⟨j, h6, h7⟩ := back hd r J h
        have := (hJ.1 (List.of_mem_zip h6).1).2
        rw [h7, ← ne_zero_iff] at this
        exact h0 this
    · obtain ⟨j, h6, h7⟩ := back hd r J h
      rw [← h7]
      exact (C.choices_iff (hJ.1 (List.of_mem_zip h6).1).1).1 (d3 _ h6)
  · intro ds hd ds' hd' h
    rw [List.mem_toFinset] at hd hd'
    obtain ⟨d1, d2, d3⟩ := (mem_asg q js ds).1 hd
    obtain ⟨e1, e2, e3⟩ := (mem_asg q js ds').1 hd'
    refine zip_ext hn d2 e2 fun z hz => ?_
    have hj := (hJ.1 (List.of_mem_zip hz).1).1
    have h5 := c5_val (lt5 hd _ (List.of_mem_zip hz).2)
    have h6 := sg_in (k := k) (s := s) d1 hz hj h5
    have h7 : sg k s js ds' (c5 z.2) = (⟨sl k s z.1, sl_lt hj⟩ : Fin (k + 4)).succ := by
      rw [← show sg k s js ds (c5 z.2) = sg k s js ds' (c5 z.2) from congrFun h _]
      exact Fin.ext (by rw [h6, Fin.val_succ])
    obtain ⟨j, h8, h9⟩ := back hd' _ _ h7
    have : j = z.1 := by rw [← lb_sl k s j, h9, lb_sl]
    subst this
    rw [h5] at h8; exact h8
  · intro σ hσ
    obtain ⟨c1, c2⟩ := (Finset.mem_filter.1 hσ).2
    have ex : ∀ j, ∃ r : Fin 5, j ∈ js → (σ r).1 = sl k s j + 1 := by
      intro j
      by_cases hj : j ∈ js
      · obtain ⟨h1, h2⟩ := hJ.1 hj
        have := c1 ⟨sl k s j, sl_lt h1⟩
        rw [if_pos ((ne_zero_iff _ _).2 h2)] at this
        obtain ⟨r, hr⟩ := Finset.card_eq_one.1 this
        have hr : r ∈ ({r | σ r = (⟨sl k s j, sl_lt h1⟩ : Fin (k + 4)).succ} : Finset (Fin 5)) := by
          rw [hr]; exact Finset.mem_singleton_self r
        exact ⟨r, fun _ => by rw [(Finset.mem_filter.1 hr).2, Fin.val_succ]⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose f hf using ex
    have zz : ∀ z, z ∈ js.zip (js.map fun j => (f j).1) ↔ z.1 ∈ js ∧ z.2 = (f z.1).1 := fun z => zip_map_mem
    have dn : (js.map fun j => (f j).1).Nodup := by
      refine List.Nodup.map_on ?_ hn
      intro a ha b hb e
      have e : f a = f b := Fin.ext e
      have h1 := hf a ha
      rw [e, hf b hb] at h1
      rw [← lb_sl k s a, ← lb_sl k s b]; congr 1; omega
    have dm : (js.map fun j => (f j).1) ∈ Kernel.assignments q js := by
      refine (mem_asg q js _).2 ⟨dn, by simp, fun z hz => ?_⟩
      obtain ⟨h1, h2⟩ := (zz z).1 hz
      obtain ⟨h3, h4⟩ := hJ.1 h1
      rw [C.choices_iff h3, h2]
      exact c2 (f z.1) ⟨sl k s z.1, sl_lt h3⟩ (Fin.ext (by rw [hf _ h1, Fin.val_succ]))
    refine ⟨_, List.mem_toFinset.2 dm, ?_⟩
    funext r
    by_cases hr : r.1 ∈ js.map fun j => (f j).1
    · obtain ⟨j, hj, e⟩ := List.mem_map.1 hr
      have e : f j = r := Fin.ext e
      refine Fin.ext ?_
      rw [sg_in dn ((zz (j, r.1)).2 ⟨hj, by rw [e]⟩) (hJ.1 hj).1 rfl, ← e, hf j hj]
    · rw [sg_out hr]
      by_contra h
      obtain ⟨J, hJ'⟩ := Fin.exists_succ_eq.2 (Ne.symm h)
      have h0 : u J ≠ 0 := by
        intro h0
        have := c1 J
        rw [if_neg (not_not.2 h0), Finset.card_eq_zero] at this
        have hm : r ∈ ({r | σ r = J.succ} : Finset (Fin 5)) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ'.symm⟩
        rw [this] at hm; simp at hm
      obtain ⟨_, h2, h3⟩ := live J h0
      have h4 := c1 J
      rw [if_pos h0] at h4
      have h5 : f (lb k s J.1) = r := Finset.card_le_one.1 h4.le _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext (by rw [hf _ h2, h3, Fin.val_succ])⟩) _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ'.symm⟩)
      exact hr (List.mem_map.2 ⟨_, h2, by rw [h5]⟩)

end OMA.NB

namespace OMA.NB
open OMA.Reid.M2.CaseCheck
open Classical Finset Function

variable {k s : ℕ} {q : Kernel.NamedWitness} {cN : ℕ → ℕ}

/-! ## The row of one slot vector -/

/-- End code of the slot leaving through `r`. -/
def gE (u : Fin (k + 4) → Fin (k + 17)) (σ : Fin 5 → Fin (k + 5)) (r : Fin 5) : ℕ :=
  (u (Fin.ofNat (k + 4) ((σ r).1 - 1))).1

def okE (e5 : Fin 5 → Fin 5 → Bool) (cN : ℕ → ℕ) (u : Fin (k + 4) → Fin (k + 17)) (σ : Fin 5 → Fin (k + 5))
    (p : Fin 5 × Fin 5) : Bool :=
  if σ p.1 = 0 then e5 p.1 p.2 else
    p.2 == 4 || !Nat.testBit (if gE u σ p.1 ≤ 16 then gE u σ p.1 - 1 else cN (gE u σ p.1 - 17)) p.2.1

def gainE (w : Fin 5 → ℕ → ℕ) (σ : Fin 5 → Fin (k + 5)) (p : Fin 5 × Fin 5) : ℤ :=
  (w p.1 (if σ p.1 = 0 then p.2.1 else 4 + (σ p.1).1) : ℤ)

def lossE (w : Fin 5 → ℕ → ℕ) (u : Fin (k + 4) → Fin (k + 17)) (σ : Fin 5 → Fin (k + 5))
    (p : Fin 5 × Fin 5) : ℤ :=
  -(w p.2 (if σ p.1 = 0 then p.1.1 else if gE u σ p.1 ≤ 16 then k + 5 + p.2.1 else gE u σ p.1 - 12) : ℤ)

def wordE (e5 : Fin 5 → Fin 5 → Bool) (cN : ℕ → ℕ) (w : Fin 5 → ℕ → ℕ) (u : Fin (k + 4) → Fin (k + 17))
    (σ : Fin 5 → Fin (k + 5)) (l : List (Fin 5)) : ℤ :=
  mt ((l.zip (l.rotate 1)).filter fun p => !okE e5 cN u σ p)
    (∑ p ∈ (l.zip (l.rotate 1)).toFinset, gainE w σ p) (lossE w u σ)

def fixE (w : Fin 5 → ℕ → ℕ) (u : Fin (k + 4) → Fin (k + 17)) (σ : Fin 5 → Fin (k + 5)) : ℤ :=
  ∑ r : Fin 5, if 0 < (σ r).1 ∧ (σ r).1 ≤ k ∧
    u = update (0 : Fin (k + 4) → Fin (k + 17)) (Fin.ofNat (k + 4) ((σ r).1 - 1)) (Fin.ofNat (k + 17) (16 + (σ r).1))
    then (w r (4 + (σ r).1) : ℤ) else 0

/-- The row of `u`, with the cyclic words of each `σ` given by `W`. -/
noncomputable def rowE (s : ℕ) (e5 : Fin 5 → Fin 5 → Bool) (cN : ℕ → ℕ) (w : Fin 5 → ℕ → ℕ) (u : Fin (k + 4) → Fin (k + 17))
    (W : (Fin 5 → Fin (k + 5)) → Finset (List (Fin 5))) : ℤ :=
  ∑ σ : Fin 5 → Fin (k + 5), if Cond k s cN u σ then (∑ l ∈ W σ, wordE e5 cN w u σ l) + fixE w u σ else 0

/-- Membership in the word sets of the statement. -/
def IsW (u : Fin (k + 4) → Fin (k + 17)) (W : (Fin 5 → Fin (k + 5)) → Finset (List (Fin 5))) : Prop :=
  ∀ σ l, l ∈ W σ ↔ (l.Nodup ∧ l ≠ [] ∧ ∀ z ∈ l, l.headD 0 ≤ z) ∧
    ((u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l)

/-! ## Columns and losses -/

theorem Ctx.colv (C : Ctx k s q cN) {g : ℕ} (hg : g < k + 17) (h0 : g ≠ 0)
    (hv : g ≤ 16 → Kernel.has (g - 1) s = false) :
    (Kernel.columns q)[cd s g - 1]?.getD 0 = if g ≤ 16 then g - 1 else cN (g - 17) := by
  have e : Kernel.columns q = cols s ++ q.names := by unfold Kernel.columns cols; rw [C.sp]
  have hk := C.hk
  have hl := cols_len s C.hs
  rw [e]
  by_cases h : g ≤ 16
  · obtain ⟨_, h2, h3⟩ := dc_cd s C.hs g (by omega) fun a _ => hv a
    have h2 := h2 h
    have h3 := h3 h h0
    rw [if_pos h, List.getElem?_append_left (by omega)]; exact h3.2
  · rw [if_neg h, cd_big (by omega), List.getElem?_append_right (by omega), hl, ← C.nm (g - 17) (by omega)]
    congr 2

theorem Ctx.colv_lt (C : Ctx k s q cN) {g : ℕ} (hg : g < k + 17) (h0 : g ≠ 0)
    (hv : g ≤ 16 → Kernel.has (g - 1) s = false) :
    (if g ≤ 16 then g - 1 else cN (g - 17)) < 16 := by
  split_ifs with h
  · omega
  · exact C.lt _ (by omega)

theorem Ctx.bad_eq (C : Ctx k s q cN) {g : ℕ} (hg : g < k + 17) (h0 : g ≠ 0)
    (hv : g ≤ 16 → Kernel.has (g - 1) s = false) {y : Fin 5} :
    (!(y == 4 || !Nat.testBit (if g ≤ 16 then g - 1 else cN (g - 17)) y.1)) =
      Kernel.wins q y.1 (cd s g - 1) := by
  unfold Kernel.wins
  rw [C.colv hg h0 hv, Kernel.has_eq]
  have h16 := C.colv_lt hg h0 hv
  by_cases h : y = 4
  · subst h
    rw [show ((4 : Fin 5)).1 = 4 from rfl, test_big _ h16]; rfl
  · rw [beq_eq_false_iff_ne.2 h]; simp

theorem Ctx.loss_eq (C : Ctx k s q cN) {g : ℕ} (hg : g < k + 17) (h0 : g ≠ 0)
    (hv : g ≤ 16 → Kernel.has (g - 1) s = false) {y : Fin 5} (hw : Kernel.wins q y.1 (cd s g - 1) = true) :
    wF k s q cN y (if g ≤ 16 then k + 5 + y.1 else g - 12) = Kernel.loss q y.1 (cd s g - 1) := by
  have hk := C.hk
  have hs := C.hs
  unfold Kernel.loss
  rw [if_pos hw]
  unfold Kernel.wins at hw
  rw [C.colv hg h0 hv, Kernel.has_eq] at hw
  have h16 := C.colv_lt hg h0 hv
  have hy4 : y.1 ≠ 4 := fun e => by rw [e, test_big _ h16] at hw; cases hw
  have hy := y.2
  unfold wF
  by_cases h : g ≤ 16
  · have h2 := (dc_cd s C.hs g (by omega) fun a _ => hv a).2.1 h
    have h3 := ((dc_cd s C.hs g (by omega) fun a _ => hv a).2.2 h h0).1
    rw [if_pos h] at hw ⊢
    have hys : y.1 ≠ s := fun e => by
      have := hv h; rw [Kernel.has_eq, ← e, hw] at this; cases this
    rw [if_neg (by omega), if_pos (show cd s g - 1 < 8 by omega), C.len]
    have e : k + 5 + y.1 - 5 = k + y.1 := by omega
    have hok : okN k s cN (k + y.1) y.1 := ⟨by omega, by omega, by rw [if_neg (by omega)]⟩
    rw [e, if_pos hok]
    congr 1
    unfold Kernel.other lb
    rw [C.sp, oth_idx s hs _ (by omega) hys]
    split_ifs <;> omega
  · rw [if_neg h] at hw ⊢
    rw [cd_big (by omega), if_neg (by omega), if_neg (show ¬g - 8 - 1 < 8 by omega)]
    have e : g - 12 - 5 = g - 17 := by omega
    have e' : g - 8 - 1 - 8 = g - 17 := by omega
    have hok : okN k s cN (g - 17) y.1 := ⟨by omega, by omega, by rw [if_pos (by omega)]; exact hw⟩
    rw [e, e', if_pos hok, lb_small (by omega)]

theorem tour (K : Kernel.KindTag) : ∀ x < 5, ∀ y < 5, x ≠ y → (Kernel.edgesOf K).contains (x, y) = false →
    (Kernel.edgesOf K).contains (y, x) = true := by
  cases K <;> decide +kernel

/-! ## One word -/

/-- What the row needs to know about a choice of slots. -/
structure Good (k s : ℕ) (u : Fin (k + 4) → Fin (k + 17)) (js ds : List ℕ) (σ : Fin 5 → Fin (k + 5)) : Prop where
  nd : ds.Nodup
  len : ds.length = js.length
  live : ∀ z ∈ js.zip ds, z.1 < k + 3 ∧ uN u (sl k s z.1) ≠ 0 ∧ z.2 < 5
  inn : ∀ z ∈ js.zip ds, (σ (c5 z.2)).1 = sl k s z.1 + 1
  out : ∀ r : Fin 5, r.1 ∉ ds → σ r = 0

theorem Good.g {u : Fin (k + 4) → Fin (k + 17)} {js ds : List ℕ} {σ : Fin 5 → Fin (k + 5)}
    (G : Good k s u js ds σ) {z : ℕ × ℕ} (hz : z ∈ js.zip ds) : gE u σ (c5 z.2) = uN u (sl k s z.1) := by
  unfold gE
  rw [G.inn z hz, Nat.add_sub_cancel, uN_cast u (sl_lt (G.live z hz).1)]

theorem Good.ne {u : Fin (k + 4) → Fin (k + 17)} {js ds : List ℕ} {σ : Fin 5 → Fin (k + 5)}
    (G : Good k s u js ds σ) {z : ℕ × ℕ} (hz : z ∈ js.zip ds) : σ (c5 z.2) ≠ 0 := by
  intro h
  have := G.inn z hz
  rw [h] at this; simp at this

theorem Good.iff {u : Fin (k + 4) → Fin (k + 17)} {js ds : List ℕ} {σ : Fin 5 → Fin (k + 5)}
    (G : Good k s u js ds σ) (r : Fin 5) : σ r ≠ 0 ↔ r.1 ∈ ds := by
  constructor
  · intro h; by_contra h'; exact h (G.out r h')
  · intro h
    obtain ⟨j, hj⟩ := zip_right G.len r.1 h
    have := G.ne hj
    rwa [c5_self] at this

def crd (q : Kernel.NamedWitness) (js ds : List ℕ) : ℕ :=
  ((js.zip ds).map fun x => Kernel.depart q x.1 x.2).sum

theorem Ctx.word_eq (C : Ctx k s q cN) {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u) {js ds : List ℕ}
    {σ : Fin 5 → Fin (k + 5)} (G : Good k s u js ds σ) (hd : ds ∈ Kernel.assignments q js) (hne : js ≠ [])
    {e5 : Fin 5 → Fin 5 → Bool} (he : ∀ x y : Fin 5, e5 x y = (Kernel.edgesOf q.kind).contains (x.1, y.1))
    {xs : List ℕ} (hx : xs ∈ Kernel.words) (hsub : ∀ d ∈ ds, d ∈ xs) :
    wordE e5 cN (wF k s q cN) u σ (toF xs) =
      Kernel.scalar k (Kernel.fromWord q ds (crd q js ds) xs) (Kernel.address k (St s u) js) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := words_facts xs hx
  obtain ⟨_, _, _, g4, g5⟩ := words_fin xs hx
  have hsub' : ds.all (xs.contains ·) = true := by
    rw [List.all_eq_true]; intro d h; rw [List.contains_iff_mem]; exact hsub d h
  have hch := ((mem_asg q js ds).1 hd).2.2
  have hlen := C.len
  -- links whose source does not leave the core
  have hin : ∀ e ∈ inside ds xs, σ (c5 e.1) = 0 ∧ (c5 e.1).1 = e.1 ∧ (c5 e.2).1 = e.2 ∧ e.1 ≠ e.2 := by
    intro e h
    obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    have h2 : e.1 ∉ ds := by simpa using h2
    obtain ⟨_, h3, h4⟩ := f4 e h1
    refine ⟨G.out _ (by rw [c5_val h3]; exact h2), c5_val h3, c5_val h4, ?_⟩
    rcases f5 with h5 | h5
    · exfalso
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h5
      have h6 : e.1 ∈ [x] := by rw [← f3]; exact List.mem_map.2 ⟨e, h1, rfl⟩
      obtain ⟨j, js', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨d, h7⟩ := zip_left G.len j (by simp)
      have h8 := (List.of_mem_zip h7).2
      have h9 := hsub d h8
      rw [List.mem_singleton] at h6 h9
      exact h2 (by rw [h6, ← h9]; exact h8)
    · exact h5 e h1
  have hz5 : ∀ z ∈ js.zip ds, nx xs z.2 < 5 := by
    intro z hz
    have : z.2 ∈ (Kernel.links xs).map Prod.fst := by rw [f3]; exact hsub _ (List.of_mem_zip hz).2
    obtain ⟨p, hp, e⟩ := List.mem_map.1 this
    unfold nx; rw [← e, (f4 p hp).1]; exact (f4 p hp).2.2
  have hv := fun z (hz : z ∈ js.zip ds) => hu.col (sl k s z.1)
  have hdig : ∀ z ∈ js.zip ds, Kernel.slotVal k (St s u) z.1 = cd s (uN u (sl k s z.1)) := fun z hz =>
    slot_St C.hk C.hs hu (G.live z hz).1
  have hp := links_perm hx G.len G.nd hsub
  -- the two filters
  have hF1 : (inside ds xs).filter (fun e => !okE e5 cN u σ (cp e)) =
      (inside ds xs).filter fun e => !(Kernel.edgesOf q.kind).contains e := by
    refine List.filter_congr fun e h => ?_
    obtain ⟨h1, h2, h3, _⟩ := hin e h
    unfold okE cp
    rw [if_pos h1, he, h2, h3]
  have hF2 : (js.zip ds).filter (fun z => !okE e5 cN u σ (cp (z.2, nx xs z.2))) =
      (js.zip ds).filter fun z => Kernel.wins q (nx xs z.2) (Kernel.slotVal k (St s u) z.1 - 1) := by
    refine List.filter_congr fun z hz => ?_
    unfold okE cp
    rw [if_neg (G.ne hz), G.g hz, hdig z hz]
    have := C.bad_eq (uN_lt u (sl k s z.1)) (G.live z hz).2.1 (fun h => hv z hz h (G.live z hz).2.1)
      (y := c5 (nx xs z.2))
    rw [c5_val (hz5 z hz)] at this
    simpa only [c5_val (hz5 z hz)] using this
  have hAB := PAB (k := k) (Kernel.letA q) (Kernel.letL q) (Kernel.wins q) (Kernel.loss q) (nx xs) (St s u)
    (fun h e he => letA_eq q h (by rw [hlen]; exact he)) (fun h e he => letL_eq q h (by rw [hlen]; exact he))
    (fun h e hb => by unfold Kernel.loss; rw [hb]; rfl) js ds G.len
  have hK := kword q ds xs (crd q js ds) (Kernel.address k (St s u) js) hsub'
  rw [hlen] at hK
  unfold wordE
  rw [hK, g4, List.filter_map, mt_map, List.sum_toFinset _ g5, List.map_map]
  simp only [Function.comp_def]
  rw [mt_perm (hp.filter fun e => !okE e5 cN u σ (cp e)), List.filter_append, List.filter_map]
  simp only [Function.comp_def]
  rw [hF1, hF2, mt_app (V' := fun e => -(Kernel.wt q ((Kernel.edgesOf q.kind).idxOf e.swap) : ℤ))
    (l := fun z => (Kernel.loss q (nx xs z.2) (Kernel.slotVal k (St s u) z.1 - 1) : ℤ))]
  · unfold Kernel.WA Kernel.WB
    rw [hlen, hAB.1, hAB.2]
    refine mt_congr (fun h0 => ?_) fun _ _ => rfl
    congr 2
    rw [(hp.map _).sum_eq, List.map_append, List.sum_append, List.map_map, add_comm]
    push_cast
    congr 1
    · unfold crd
      rw [Nat.cast_list_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun z hz => ?_)
      have h3 := G.live z hz
      have h4 := c5_val h3.2.2
      simp only [Function.comp_def, gainE, cp]
      simp only [if_neg (G.ne hz), G.inn z hz]
      unfold wF
      have e : 4 + (sl k s z.1 + 1) - 5 = sl k s z.1 := by omega
      rw [if_neg (by omega), e, h4, if_pos ((C.choices_iff h3.1).1 (hch z hz)), lb_sl]
    · rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun e h => ?_)
      obtain ⟨h1, h2, h3, _⟩ := hin e h
      have hc : (Kernel.edgesOf q.kind).contains e = true := by
        by_contra hc
        have : e ∈ (inside ds xs).filter fun e => !(Kernel.edgesOf q.kind).contains e :=
          List.mem_filter.2 ⟨h, by simpa using hc⟩
        rw [h0] at this; simp at this
      simp only [Function.comp_def, gainE, cp]
      simp only [if_pos h1, h3]
      unfold wF
      rw [if_pos (f4 e (List.mem_filter.1 h).1).2.2, h2, if_pos hc]
  · intro e h
    obtain ⟨h, h'⟩ := List.mem_filter.1 h
    obtain ⟨h1, h2, h3, h4⟩ := hin e h
    have h5 := f4 e (List.mem_filter.1 h).1
    simp only [lossE, cp]
    simp only [if_pos h1, h2]
    unfold wF
    rw [if_pos h5.2.1, h3, if_pos (tour _ e.1 h5.2.1 e.2 h5.2.2 h4 (by simpa using h'))]
    rfl
  · intro z h
    obtain ⟨hz, h'⟩ := List.mem_filter.1 h
    simp only [lossE, cp]
    simp only [if_neg (G.ne hz), G.g hz, hdig z hz]
    rw [hdig z hz] at h'
    have := C.loss_eq (uN_lt u (sl k s z.1)) (G.live z hz).2.1 (fun h => hv z hz h (G.live z hz).2.1)
      (y := c5 (nx xs z.2)) (by rw [c5_val (hz5 z hz)]; exact h')
    rw [this, c5_val (hz5 z hz)]

/-! ## The closing term -/

def fixP (q : Kernel.NamedWitness) (js ds : List ℕ) : List Kernel.Piece :=
  match js with
  | [j] => if j < q.names.length then Kernel.boxTerm true (crd q js ds) [Kernel.bit (8 + j)] else []
  | _ => []

theorem rect_eq (q : Kernel.NamedWitness) {js : List ℕ} (h : js ≠ []) : Kernel.rectangles q js =
    (Kernel.assignments q js).flatMap fun ds =>
      Kernel.words.flatMap (Kernel.fromWord q ds (crd q js ds)) ++ fixP q js ds := by
  rcases js with _ | ⟨j, _ | ⟨j', js⟩⟩
  · exact absurd rfl h
  · rfl
  · rfl

theorem Ctx.fix_eq (C : Ctx k s q cN) {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u) {ds : List ℕ}
    {σ : Fin 5 → Fin (k + 5)} (G : Good k s u (Js s u) ds σ) (hd : ds ∈ Kernel.assignments q (Js s u)) :
    fixE (wF k s q cN) u σ = Kernel.scalar k (fixP q (Js s u) ds) (Ad s u) := by
  have hJ : ∀ {j}, j ∈ Js s u ↔ j < k + 3 ∧ uN u (sl k s j) ≠ 0 := mem_Js C.hk C.hs hu
  have hn : (Js s u).Nodup := Kernel.fields_nodup _ _
  have hch := ((mem_asg q _ ds).1 hd).2.2
  have hk := C.hk
  by_cases hE : ∃ j, Js s u = [j] ∧ j < k ∧ uN u j = 17 + j
  · obtain ⟨j, h1, h2, h3⟩ := hE
    have hdig := slot_St C.hk C.hs hu (j := j) (by omega)
    rw [sl_small h2, h3, cd_big (by omega)] at hdig
    unfold Ad
    rw [h1] at G hd hch ⊢
    have hlen := G.len
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 (show ds.length = 1 from hlen)
    have hz : (j, d) ∈ [j].zip [d] := by simp
    have g1 := G.inn _ hz
    have g2 := G.live _ hz
    have g3 := (C.choices_iff g2.1).1 (hch _ hz)
    rw [sl_small h2] at g1 g3
    have hR : Kernel.scalar k (fixP q [j] [d]) (Kernel.address k (St s u) [j]) = Kernel.depart q j d := by
      unfold fixP Kernel.scalar
      simp only [C.len, h2, ↓reduceIte, Kernel.total_box, Kernel.hits, crd]
      have e : Kernel.address k (St s u) [j] % Kernel.endCount k = 8 + j := by
        show (Kernel.slotVal k (St s u) j - 1 + Kernel.endCount k * 0) % Kernel.endCount k = 8 + j
        rw [hdig, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (by unfold Kernel.endCount; omega)]; omega
      rw [e, Kernel.has_bit]
      simp
    rw [hR]
    unfold fixE
    have c := c5_val g2.2.2
    rw [Finset.sum_eq_single (c5 d)]
    · rw [g1, if_pos]
      · unfold wF
        have e : 4 + (j + 1) - 5 = j := by omega
        rw [if_neg (by omega), e, c, if_pos g3, lb_small h2]
      · refine ⟨by omega, by omega, ?_⟩
        funext x
        have hxj : (Fin.ofNat (k + 4) (j + 1 - 1)).1 = j := Nat.mod_eq_of_lt (by omega)
        by_cases hx : x = Fin.ofNat (k + 4) (j + 1 - 1)
        · rw [hx, update_self]
          refine Fin.ext ?_
          rw [← uN_val, hxj, h3]
          show _ = (16 + (j + 1)) % (k + 17)
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        · rw [update_of_ne hx]
          by_contra h0
          have h0' : uN u x.1 ≠ 0 := (ne_zero_iff u x).1 h0
          have h4 : x.1 ≠ k + s := fun e => h0' (e ▸ hu.dum)
          have h5 : lb k s x.1 ∈ Js s u := hJ.2 ⟨lb_lt C.hs x.2 h4, by rw [sl_lb h4]; exact h0'⟩
          rw [h1, List.mem_singleton] at h5
          refine hx (Fin.ext ?_)
          rw [hxj, ← sl_lb h4, h5, sl_small h2]
    · intro r _ hr
      have : σ r = 0 := G.out r fun h => hr (by
        rw [List.mem_singleton] at h; exact Fin.ext (by rw [h, c]))
      rw [this]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hL : fixE (wF k s q cN) u σ = 0 := by
      unfold fixE
      refine Finset.sum_eq_zero fun r _ => if_neg ?_
      rintro ⟨h1, h2, h3⟩
      generalize (σ r).1 = m at h1 h2 h3
      have hxj : (Fin.ofNat (k + 4) (m - 1)).1 = m - 1 := Nat.mod_eq_of_lt (by omega)
      have h4 : uN u (m - 1) = 16 + m := by
        have := congrArg Fin.val (congrFun h3 (Fin.ofNat (k + 4) (m - 1)))
        rw [update_self, ← uN_val, hxj] at this
        rw [this]; exact Nat.mod_eq_of_lt (by omega)
      have h5 : ∀ n, n < k + 4 → n ≠ m - 1 → uN u n = 0 := by
        intro n hn hne
        have := congrArg Fin.val (congrFun h3 ⟨n, hn⟩)
        rw [update_of_ne (fun e => hne (by rw [← hxj, ← e])), ← uN_val] at this
        exact this
      have hmem : ∀ j, j ∈ Js s u ↔ j = m - 1 := by
        intro j
        rw [hJ]
        constructor
        · rintro ⟨a, b⟩
          have : sl k s j = m - 1 := by by_contra h; exact b (h5 _ (sl_lt a) h)
          rw [← lb_sl k s j, this, lb_small (by omega)]
        · rintro rfl
          rw [sl_small (by omega), h4]; exact ⟨by omega, by omega⟩
      refine hE ⟨m - 1, ?_, by omega, by rw [h4]; omega⟩
      refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hn (List.nodup_singleton _)).2 fun j => ?_)
      rw [hmem, List.mem_singleton]
    rw [hL]
    symm
    unfold fixP
    split
    · rename_i j e
      split_ifs with h2
      · rw [C.len] at h2
        have hj : j ∈ Js s u := by rw [e]; simp
        have hdig := slot_St C.hk C.hs hu (j := j) (by omega)
        have hj2 := (hJ.1 hj).2
        rw [sl_small h2] at hdig hj2
        have hne : uN u j ≠ 17 + j := fun h => hE ⟨j, e, h2, h⟩
        have hlt := uN_lt u j
        have hd8 : Kernel.slotVal k (St s u) j - 1 ≠ 8 + j := by
          rw [hdig]
          by_cases h16 : uN u j ≤ 16
          · have := (dc_cd s C.hs _ (by omega) (hu.col j)).2.1 h16; omega
          · rw [cd_big (by omega)]; omega
        unfold Kernel.scalar Ad
        rw [e, Kernel.total_box, Kernel.total_box]
        have ee : Kernel.address k (St s u) [j] % Kernel.endCount k = Kernel.slotVal k (St s u) j - 1 := by
          show (Kernel.slotVal k (St s u) j - 1 + Kernel.endCount k * 0) % Kernel.endCount k = _
          rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (Kernel.slot_digit _ _ _)]
        simp only [Kernel.hits, ee, Kernel.has_bit, beq_eq_false_iff_ne.2 (Ne.symm hd8)]
        simp
      · rfl
    · rfl

theorem Ctx.good (C : Ctx k s q cN) {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u) {ds : List ℕ}
    (hd : ds ∈ Kernel.assignments q (Js s u)) : Good k s u (Js s u) ds (sg k s (Js s u) ds) := by
  obtain ⟨d1, d2, d3⟩ := (mem_asg q _ ds).1 hd
  have hl : ∀ z ∈ (Js s u).zip ds, z.1 < k + 3 ∧ uN u (sl k s z.1) ≠ 0 ∧ z.2 < 5 := by
    intro z hz
    have h1 := (mem_Js C.hk C.hs hu).1 (List.of_mem_zip hz).1
    have h2 := (Kernel.assignments_spec q _ ds hd).2.1 _ (List.of_mem_zip hz).2
    exact ⟨h1.1, h1.2, by omega⟩
  exact ⟨d1, d2, hl, fun z hz => sg_in d1 hz (hl z hz).1 (c5_val (hl z hz).2.2), fun r => sg_out⟩

/-- On nonempty vectors the row is the rectangle score of the verifier. -/
theorem Ctx.row_eq (C : Ctx k s q cN) {u : Fin (k + 4) → Fin (k + 17)} (hu : Val s u) (hne : u ≠ 0)
    {e5 : Fin 5 → Fin 5 → Bool} (he : ∀ x y : Fin 5, e5 x y = (Kernel.edgesOf q.kind).contains (x.1, y.1))
    {W : (Fin 5 → Fin (k + 5)) → Finset (List (Fin 5))} (hW : IsW u W) :
    rowE s e5 cN (wF k s q cN) u W = Kernel.scalar k (Kernel.rectangles q (Js s u)) (Ad s u) := by
  have hJn : Js s u ≠ [] := by
    intro h
    refine hne (funext fun x => ?_)
    by_contra h0
    have h0' : uN u x.1 ≠ 0 := (ne_zero_iff u x).1 h0
    have h4 : x.1 ≠ k + s := fun e => h0' (e ▸ hu.dum)
    have h5 : lb k s x.1 ∈ Js s u := (mem_Js C.hk C.hs hu).2 ⟨lb_lt C.hs x.2 h4, by rw [sl_lb h4]; exact h0'⟩
    rw [h] at h5; simp at h5
  unfold rowE
  rw [C.sum_sg hu fun σ => (∑ l ∈ W σ, wordE e5 cN (wF k s q cN) u σ l) + fixE (wF k s q cN) u σ,
    rect_eq q hJn, scalar_flatMap]
  refine congrArg List.sum (List.map_congr_left fun ds hd => ?_)
  have G := C.good hu hd
  rw [scalar_append, scalar_flatMap, C.fix_eq hu G hd]
  congr 1
  rw [sum_words _ _ (hW _)]
  refine congrArg List.sum (List.map_congr_left fun xs hx => ?_)
  have hx5 := (words_facts xs hx).2.1
  by_cases hsub : ∀ d ∈ ds, d ∈ xs
  · rw [if_pos, C.word_eq hu G hd hJn he hx hsub]
    refine ⟨Or.inl hne, fun r hr => ?_⟩
    exact List.mem_map.2 ⟨r.1, hsub _ ((G.iff r).1 hr), c5_self r⟩
  · rw [if_neg]
    · have := kword_none q ds xs (crd q (Js s u) ds) (Ad s u) (by
        rw [Bool.eq_false_iff]; intro h
        refine hsub fun d hd => ?_
        have := List.all_eq_true.1 h d hd
        rwa [List.contains_iff_mem] at this)
      rw [C.len] at this; exact this.symm
    · rintro ⟨_, h⟩
      refine hsub fun d hd' => ?_
      have hd5 : d < 5 := by have := (Kernel.assignments_spec q _ ds hd).2.1 d hd'; omega
      have := h (c5 d) ((G.iff _).2 (by rw [c5_val hd5]; exact hd'))
      obtain ⟨x, h1, h2⟩ := List.mem_map.1 this
      have := congrArg Fin.val h2
      rw [c5_val hd5, c5_val (hx5 x h1)] at this
      exact this ▸ h1

/-! ## The empty vector -/

/-- Signed count of edge `i` in one cyclic word of length at least three. -/
def coe (K : Kernel.KindTag) (i : ℕ) (xs : List ℕ) : ℤ :=
  if 3 ≤ xs.length then
    mt ((Kernel.links xs).filter fun e => !(Kernel.edgesOf K).contains e)
      (((Kernel.links xs).map fun e => if (Kernel.edgesOf K).idxOf e = i then (1 : ℤ) else 0).sum)
      fun e => if (Kernel.edgesOf K).idxOf e.swap = i then -1 else 0
  else 0

theorem coe_sum (K : Kernel.KindTag) : ∀ i < 10, (Kernel.words.map (coe K i)).sum =
    (Kernel.cycles (Kernel.edgesOf K) : ℤ) - Kernel.cycles (((Kernel.edgesOf K)[i]?.getD (0, 0)).swap ::
      (Kernel.edgesOf K).erase ((Kernel.edgesOf K)[i]?.getD (0, 0))) := by
  cases K <;> decide +kernel

theorem idx_lt (K : Kernel.KindTag) {e : ℕ × ℕ} (h : (Kernel.edgesOf K).contains e = true) :
    (Kernel.edgesOf K).idxOf e < 10 := by
  have : (Kernel.edgesOf K).length = 10 := by cases K <;> rfl
  rw [← this]; exact List.idxOf_lt_length_of_mem (List.contains_iff_mem.1 h)

theorem empty_word (K : Kernel.KindTag) (f : ℕ → ℤ) {xs : List ℕ} (hx : xs ∈ Kernel.words) :
    (if 3 ≤ xs.length then
      mt ((Kernel.links xs).filter fun e => !(Kernel.edgesOf K).contains e)
        (((Kernel.links xs).map fun e => f ((Kernel.edgesOf K).idxOf e)).sum)
        fun e => -f ((Kernel.edgesOf K).idxOf e.swap)
    else 0) = ∑ i ∈ Finset.range 10, f i * coe K i xs := by
  unfold coe
  split_ifs with h3
  · have hpick : ∀ n < 10, ∀ c : ℤ, ∑ i ∈ Finset.range 10, f i * (if n = i then c else 0) = f n * c := by
      intro n hn c
      simp [Finset.sum_ite_eq, hn]
    obtain ⟨_, _, _, f4, f5, _⟩ := words_facts xs hx
    generalize hM : (Kernel.links xs).filter (fun e => !(Kernel.edgesOf K).contains e) = M
    rcases M with _ | ⟨e, _ | ⟨e', M⟩⟩
    · have hall : ∀ e ∈ Kernel.links xs, (Kernel.edgesOf K).contains e = true := by
        intro e he
        by_contra hc
        have : e ∈ (Kernel.links xs).filter fun e => !(Kernel.edgesOf K).contains e :=
          List.mem_filter.2 ⟨he, by simpa using hc⟩
        rw [hM] at this; simp at this
      simp only [mt]
      clear hM f4 f5
      revert hall
      induction Kernel.links xs with
      | nil => simp
      | cons e L ih =>
        intro hall
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
        rw [ih fun e he => hall e (by simp [he]), hpick _ (idx_lt K (hall e (by simp))), mul_one]
    · have he : e ∈ (Kernel.links xs).filter fun e => !(Kernel.edgesOf K).contains e := by rw [hM]; simp
      obtain ⟨h1, h2⟩ := List.mem_filter.1 he
      have h4 := f4 e h1
      have h5 : e.1 ≠ e.2 := (f5.resolve_left (by omega)) e h1
      have h6 := tour K e.1 h4.2.1 e.2 h4.2.2 h5 (by simpa using h2)
      simp only [mt]
      rw [hpick _ (idx_lt K (e := e.swap) h6)]; ring
    · simp [mt]
  · simp

theorem empty_scalar (q : Kernel.NamedWitness) (k : ℕ) : Kernel.scalar k (Kernel.emptyTerms q) 0 =
    ∑ i ∈ Finset.range 10, (Kernel.wt q i : ℤ) * (Kernel.words.map (coe q.kind i)).sum := by
  unfold Kernel.emptyTerms
  rw [scalar_flatMap, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
  rw [coe_sum q.kind i (List.mem_range.1 hi)]
  by_cases h : Kernel.wt q i = 0
  · simp [h, Kernel.scalar, Kernel.total]
  · simp only [beq_eq_false_iff_ne.2 h, Bool.false_eq_true, ↓reduceIte]
    simp [Kernel.scalar, Kernel.total, Kernel.amount, Kernel.incidence, Kernel.hits, mul_sub]

theorem Ctx.row_zero (C : Ctx k s q cN) {e5 : Fin 5 → Fin 5 → Bool}
    (he : ∀ x y : Fin 5, e5 x y = (Kernel.edgesOf q.kind).contains (x.1, y.1))
    {W : (Fin 5 → Fin (k + 5)) → Finset (List (Fin 5))}
    (hW : IsW (0 : Fin (k + 4) → Fin (k + 17)) W) :
    rowE s e5 cN (wF k s q cN) (0 : Fin (k + 4) → Fin (k + 17)) W = Kernel.scalar k (Kernel.emptyTerms q) 0 := by
  unfold rowE
  rw [Finset.sum_eq_single 0]
  · rw [if_pos]
    · have hf : fixE (wF k s q cN) (0 : Fin (k + 4) → Fin (k + 17)) (0 : Fin 5 → Fin (k + 5)) = 0 := by
        unfold fixE; simp
      rw [hf, add_zero, sum_words _ _ (hW 0), empty_scalar]
      have swap : ∀ L : List (List ℕ), (L.map fun xs => ∑ i ∈ Finset.range 10, (Kernel.wt q i : ℤ) * coe q.kind i xs).sum =
          ∑ i ∈ Finset.range 10, (Kernel.wt q i : ℤ) * (L.map (coe q.kind i)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib]
      rw [← swap]
      refine congrArg List.sum (List.map_congr_left fun xs hx => ?_)
      rw [← empty_word q.kind (fun i => (Kernel.wt q i : ℤ)) hx]
      obtain ⟨_, _, _, f4, f5, _⟩ := words_facts xs hx
      obtain ⟨_, _, _, g4, g5⟩ := words_fin xs hx
      have hl : (toF xs).length = xs.length := by simp [toF]
      by_cases h3 : 3 ≤ xs.length
      · rw [if_pos ⟨Or.inr (by rw [hl]; exact h3), fun r hr => absurd rfl hr⟩, if_pos h3]
        unfold wordE
        rw [g4, List.filter_map, mt_map, List.sum_toFinset _ g5, List.map_map]
        have e1 : (Kernel.links xs).filter ((fun p => !okE e5 cN (0 : Fin (k + 4) → Fin (k + 17))
            (0 : Fin 5 → Fin (k + 5)) p) ∘ cp) =
            (Kernel.links xs).filter fun e => !(Kernel.edgesOf q.kind).contains e := by
          refine List.filter_congr fun e h => ?_
          have h4 := f4 e h
          simp only [Function.comp_def, okE, cp, Pi.zero_apply, ↓reduceIte]
          rw [he, c5_val h4.2.1, c5_val h4.2.2]
        rw [e1]
        refine mt_congr (fun h0 => ?_) fun e hm => ?_
        · refine congrArg List.sum (List.map_congr_left fun e h => ?_)
          have h4 := f4 e h
          have hc : (Kernel.edgesOf q.kind).contains e = true := by
            by_contra hc
            have : e ∈ (Kernel.links xs).filter fun e => !(Kernel.edgesOf q.kind).contains e :=
              List.mem_filter.2 ⟨h, by simpa using hc⟩
            rw [h0] at this; simp at this
          simp only [Function.comp_def, gainE, cp, Pi.zero_apply, ↓reduceIte, wF]
          simp only [c5_val h4.2.1, c5_val h4.2.2, if_pos h4.2.2, if_pos hc]
        · obtain ⟨h, h'⟩ := List.mem_filter.1 hm
          have h4 := f4 e h
          have h5 : e.1 ≠ e.2 := (f5.resolve_left (by omega)) e h
          simp only [lossE, cp, Pi.zero_apply, ↓reduceIte, wF]
          simp only [c5_val h4.2.1, c5_val h4.2.2, if_pos h4.2.1, if_pos (tour _ e.1 h4.2.1 e.2 h4.2.2 h5 (by simpa using h'))]
          rfl
      · rw [if_neg h3, if_neg]
        rintro ⟨h | h, _⟩
        · exact h rfl
        · exact h3 (hl ▸ h)
    · refine ⟨fun j => ?_, fun r j h => absurd h (Fin.succ_ne_zero j).symm⟩
      rw [if_neg (by simp), Finset.card_eq_zero]
      ext r
      simp [(Fin.succ_ne_zero j).symm]
  · intro σ _ hσ
    refine if_neg fun h => hσ (funext fun r => ?_)
    by_contra h0
    obtain ⟨J, hJ⟩ := Fin.exists_succ_eq.2 h0
    have := h.1 J
    rw [if_neg (by simp), Finset.card_eq_zero] at this
    have hm : r ∈ ({r | σ r = J.succ} : Finset (Fin 5)) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hJ.symm⟩
    rw [this] at hm; simp at hm
  · intro h; exact absurd (Finset.mem_univ _) h

end OMA.NB

namespace OMA.NB
open OMA.Reid.M2.CaseCheck
open Classical Finset Function

variable {k s : ℕ} {q : Kernel.NamedWitness} {cN : ℕ → ℕ}

/-! ## The slot vector of a state -/

def dU (k s t : ℕ) : Fin (k + 4) → Fin (k + 17) := fun x =>
  if x.1 = k + s then 0 else Fin.ofNat (k + 17) (dc s (Kernel.slotVal k t (lb k s x.1)))

theorem dc_lt (hk : k = 2 ∨ k = 3) (hs : s < 4) (t j : ℕ) : dc s (Kernel.slotVal k t j) < k + 17 := by
  have h := Kernel.slotVal_lt k t j
  unfold Kernel.stateRadix at h
  by_cases h8 : Kernel.slotVal k t j ≤ 8
  · have := (cd_dc s hs _ (by omega)).2.1 h8; omega
  · rw [dc_big (by omega)]; omega

theorem cd_dc_slot (hk : k = 2 ∨ k = 3) (hs : s < 4) (t j : ℕ) :
    cd s (dc s (Kernel.slotVal k t j)) = Kernel.slotVal k t j := by
  have h := Kernel.slotVal_lt k t j
  unfold Kernel.stateRadix at h
  exact (cd_dc s hs _ (by omega)).1

theorem dc_eq_zero (hk : k = 2 ∨ k = 3) (hs : s < 4) (t j : ℕ) :
    dc s (Kernel.slotVal k t j) = 0 ↔ Kernel.slotVal k t j = 0 := by
  constructor
  · intro h; have := cd_dc_slot hk hs t j; rw [h] at this; exact this.symm
  · intro h; rw [h]; rfl

theorem dU_dum (hs : s < 4) (t : ℕ) : uN (dU k s t) (k + s) = 0 := by
  unfold uN dU; simp

theorem dU_sl (hk : k = 2 ∨ k = 3) (hs : s < 4) (t : ℕ) {j : ℕ} (hj : j < k + 3) :
    uN (dU k s t) (sl k s j) = dc s (Kernel.slotVal k t j) := by
  unfold uN dU
  rw [dif_pos (sl_lt hj), if_neg (sl_ne k s j), lb_sl]
  exact Nat.mod_eq_of_lt (dc_lt hk hs t j)

theorem ext_sl (hs : s < 4) {u v : Fin (k + 4) → Fin (k + 17)} (h0 : uN u (k + s) = uN v (k + s))
    (h : ∀ j < k + 3, uN u (sl k s j) = uN v (sl k s j)) : u = v := by
  funext x
  refine Fin.ext ?_
  rw [← uN_val, ← uN_val]
  by_cases hx : x.1 = k + s
  · rw [hx]; exact h0
  · have := h _ (lb_lt hs x.2 hx); rwa [sl_lb hx] at this

/-- A point term of a credit is nonzero only at the parent. -/
theorem eq_dU (hk : k = 2 ∨ k = 3) (hs : s < 4) {v : Fin (k + 4) → Fin (k + 17)} (hv : Val s v) {t : ℕ}
    (hm : Kernel.occupiedMask k t = Mk s v) (ha : Ad s v = Kernel.address k t (Js s v)) : v = dU k s t := by
  have h := state_ext hk (t := St s v) (t' := t) hm.symm ha
  refine ext_sl hs (hv.dum.trans (dU_dum hs t).symm) fun j hj => ?_
  rw [dU_sl hk hs t hj, ← h j hj, slot_St hk hs hv hj, dc_cd_u hk hs hv]

theorem pt_one (hk : k = 2 ∨ k = 3) (hs : s < 4) {v : Fin (k + 4) → Fin (k + 17)} (hv : Val s v) {t : ℕ}
    (h : ∀ j < k + 3, Kernel.slotVal k t j = cd s (uN v (sl k s j))) : Kernel.pt k (Js s v) t (Ad s v) = 1 := by
  unfold Kernel.pt
  rw [if_pos]
  exact address_congr fun j hj => by
    have hj := ((mem_Js hk hs hv).1 hj).1
    rw [slot_St hk hs hv hj, h j hj]

theorem mem_le_sum {α : Type*} (f : α → ℕ) {L : List α} {a : α} (h : a ∈ L) : f a ≤ (L.map f).sum := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem oth_get : ∀ s < 4, ∀ t < 3, (Kernel.heads.filter (· != s))[t]?.getD 4 = if t < s then t else t + 1 := by
  decide +kernel

theorem Ctx.oth (C : Ctx k s q cN) {j : ℕ} (h : k ≤ j) (hj : j < k + 3) :
    (Kernel.other q)[j - k]?.getD 4 = sl k s j - k := by
  unfold Kernel.other sl
  rw [C.sp, oth_get s C.hs _ (by omega)]
  split_ifs <;> omega

/-! ## Coefficients of the transfer hypotheses -/

def dd (s : ℕ) (cN : ℕ → ℕ) (fl : ℕ → ℕ) (u : Fin (k + 4) → Fin (k + 17)) (j : Fin (k + 4)) : ℕ :=
  if j.1 < k then 1 else
    fl (j.1 - k) - #{a : Fin k | Nat.testBit (cN a.1) (j.1 - k) = true} - #{m : Fin (k + 4) | k ≤ m.1 ∧ u m ≠ 0}

def cA (u : Fin (k + 4) → Fin (k + 17)) (j : Fin (k + 4)) (v : Fin (k + 4) → Fin (k + 17)) : ℕ :=
  if update v j 0 = u ∧ (if j.1 < k then (v j).1 = 17 + j.1 else
    (v j).1 ≤ 16 ∧ Nat.testBit ((v j).1 - 1) (j.1 - k) = true) then 1 else 0

def cB (u : Fin (k + 4) → Fin (k + 17)) (j : Fin (k + 4)) (v : Fin (k + 4) → Fin (k + 17)) : ℕ :=
  #{p : Fin (k + 4) | p ≠ j ∧ v p ≠ 0 ∧ v j ≠ 0 ∧ update (update v j 0) p (v j) = u}

def cE (u : Fin (k + 4) → Fin (k + 17)) (j : Fin (k + 4)) (v : Fin (k + 4) → Fin (k + 17)) : ℕ :=
  if v j ≠ 0 ∧ v j ≠ u j ∧ update v j (u j) = u then 1 else 0

theorem uN_update_self (v : Fin (k + 4) → Fin (k + 17)) (j : Fin (k + 4)) (x : Fin (k + 17)) :
    uN (update v j x) j.1 = x.1 := by rw [uN_val, update_self]
theorem uN_update_ne (v : Fin (k + 4) → Fin (k + 17)) (j : Fin (k + 4)) (x : Fin (k + 17)) {n : ℕ} (h : n ≠ j.1) :
    uN (update v j x) n = uN v n := by
  unfold uN
  split_ifs with hn
  · rw [update_of_ne fun e => h (congrArg Fin.val e)]
  · rfl

theorem live_dU (hk : k = 2 ∨ k = 3) (hs : s < 4) (t j : ℕ) :
    j ∈ Kernel.fields k (Kernel.occupiedMask k t) ↔ j < k + 3 ∧ uN (dU k s t) (sl k s j) ≠ 0 := by
  rw [Kernel.mem_fields]
  refine and_congr_right fun hj => ?_
  rw [has_occ hk t hj, dU_sl hk hs t hj, Ne, Ne, dc_eq_zero hk hs]

theorem Ctx.budget_eq (C : Ctx k s q cN) {fl : ℕ → ℕ} (hfl : ∀ r < 4, q.floors[r]?.getD 0 = fl r) (t : ℕ)
    {j : ℕ} (hj : j < k + 3) :
    Kernel.budget q (Kernel.occupiedMask k t) j = dd s cN fl (dU k s t) ⟨sl k s j, sl_lt hj⟩ := by
  unfold Kernel.budget dd
  simp only [C.len]
  by_cases h : j < k
  · rw [if_pos h, if_pos (by rw [sl_small h]; exact h)]
  · have h' := not_lt.1 h
    have h2 := sl_ge (s := s) h'
    rw [if_neg h, if_neg (by omega), C.oth h' hj]
    have h3 := sl_lt (s := s) hj
    rw [hfl _ (by omega)]
    have e1 : (q.names.filter fun c => Kernel.has c (sl k s j - k)).length =
        #{a : Fin k | Nat.testBit (cN a.1) (sl k s j - k) = true} := by
      have en : q.names = List.ofFn fun a : Fin k => cN a.1 := by
        refine List.ext_getElem (by rw [C.len, List.length_ofFn]) fun i h1 h2 => ?_
        have := C.nm i (by rw [← C.len]; exact h1)
        rw [List.getElem?_eq_getElem h1, Option.getD_some] at this
        rw [this, List.getElem_ofFn]
      rw [en, Finset.card_filter]
      generalize sl k s j - k = h
      simp only [Kernel.has_eq]
      rcases C.hk with rfl | rfl
      · rw [Fin.sum_univ_two]
        simp only [List.ofFn_succ, List.ofFn_zero, List.filter_cons, List.filter_nil, Fin.val_zero, Fin.val_one, Fin.succ_zero_eq_one]
        split_ifs <;> simp_all
      · rw [Fin.sum_univ_three]
        simp only [List.ofFn_succ, List.ofFn_zero, List.filter_cons, List.filter_nil, Fin.val_zero, Fin.val_succ]
        split_ifs <;> simp_all
    have e2 := card_live C.hk C.hs (dU_dum C.hs t) (Kernel.fields_nodup k (Kernel.occupiedMask k t))
      (live_dU C.hk C.hs t) (fun x => k ≤ x) (fun x => decide (x ≥ k)) (fun i _ => by
        rw [decide_eq_true_eq]; unfold sl; split_ifs <;> omega)
    rw [e1, ← e2]
    congr! 2
    ext m
    simp

/-! ## One price -/

/-- If `v` agrees with the parent off slot `j` and is live there, the masks differ by `j`. -/
theorem mask_rel (hk : k = 2 ∨ k = 3) (hs : s < 4) {v : Fin (k + 4) → Fin (k + 17)} (hv : Val s v) {t j : ℕ}
    (hj : j < k + 3) (h0 : Kernel.slotVal k t j = 0) (h1 : uN v (sl k s j) ≠ 0)
    (h : ∀ i < k + 3, i ≠ j → (Kernel.slotVal k t i = 0 ↔ uN v (sl k s i) = 0)) :
    j ∈ Js s v ∧ Kernel.occupiedMask k t = Mk s v - Kernel.bit j := by
  have hmem : j ∈ Js s v := (mem_Js hk hs hv).2 ⟨hj, h1⟩
  refine ⟨hmem, ?_⟩
  have m0 := (Kernel.mask_spec hk t).1
  have m1 := (Kernel.mask_spec hk (St s v)).1
  have h3 := (Kernel.mem_fields.1 hmem).2
  have hsub := Kernel.mask_sub _ m1 j (by omega) h3
  have h2 : Kernel.has (Kernel.occupiedMask k t) j = false := by
    rw [Bool.eq_false_iff, Ne, has_occ hk t hj]; simp [h0]
  have key : Kernel.occupiedMask k t + Kernel.bit j = Mk s v := by
    have hadd := Kernel.mask_add _ m0 j (by omega) h2
    have hlt : Kernel.occupiedMask k t + Kernel.bit j < 2 ^ 6 := by
      have : ∀ m < 64, ∀ j < 6, Kernel.has m j = false → m + Kernel.bit j < 2 ^ 6 := by decide +kernel
      exact this _ m0 j (by omega) h2
    refine mask_ext hlt m1 fun x hx => ?_
    rw [hadd x hx]
    by_cases hx3 : x < k + 3
    · rw [Bool.eq_iff_iff, Bool.or_eq_true, beq_iff_eq, has_occ hk t hx3, has_occ hk _ hx3,
        slot_St hk hs hv hx3, Ne, Ne, cd_eq_zero hk hs hv]
      by_cases e : x = j
      · subst e; simp [h1]
      · rw [h x hx3 e]; simp [e]
    · have big (m : ℕ) (hm : m < 2 ^ (k + 3)) : Kernel.has m x = false := by
        rw [Kernel.has_eq]
        exact Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [big _ (occ_lt hk t), big _ (occ_lt hk _), beq_eq_false_iff_ne.2 (by omega)]; rfl
  omega

section Price
variable {X : (Fin (k + 4) → Fin (k + 17)) → ℕ}

/-- What the verifier charges to `v` for one price. -/
abbrev chg (s : ℕ) (q : Kernel.NamedWitness) (p : Kernel.NamedPrice) (v : Fin (k + 4) → Fin (k + 17)) : ℕ :=
  Kernel.loopC q (Mk s v) (Js s v) p (Ad s v) + Kernel.childC q (Mk s v) (Js s v) p (Ad s v)

theorem Ctx.cred_le (C : Ctx k s q cN) {v : Fin (k + 4) → Fin (k + 17)} (hv : Val s v) (p : Kernel.NamedPrice) :
    Kernel.credC q (Mk s v) (Js s v) p (Ad s v) ≤ if v = dU k s p.1 then
      (bif p.2.2.1 == 0 then p.2.2.2 * Kernel.budget q (Kernel.occupiedMask k p.1) p.2.1 else 2 * p.2.2.2) else 0 := by
  unfold Kernel.credC Kernel.credS Kernel.pt
  rw [C.len]
  by_cases h1 : Kernel.occupiedMask k p.1 = Mk s v
  · rw [if_pos (by rw [h1]; exact beq_self_eq_true _), ← h1]
    by_cases h2 : Ad s v = Kernel.address k p.1 (Js s v)
    · rw [if_pos (eq_dU C.hk C.hs hv h1 h2)]
      split_ifs <;> simp
    · rw [if_neg h2]; simp
  · rw [if_neg (by simpa using h1)]; exact Nat.zero_le _

theorem Ctx.sing (C : Ctx k s q cN) {v : Fin (k + 4) → Fin (k + 17)} (hv : Val s v) {j : ℕ} (hj : j < k + 3)
    (h : if sl k s j < k then uN v (sl k s j) = 17 + sl k s j else
      uN v (sl k s j) ≤ 16 ∧ Nat.testBit (uN v (sl k s j) - 1) (sl k s j - k) = true)
    (h0 : uN v (sl k s j) ≠ 0) : cd s (uN v (sl k s j)) - 1 ∈ Kernel.singletons q j := by
  have hk := C.hk
  unfold Kernel.singletons
  simp only [C.len]
  by_cases hjk : j < k
  · rw [if_pos hjk]
    rw [sl_small hjk, if_pos hjk] at h
    rw [sl_small hjk, h, cd_big (by omega), List.mem_singleton]; omega
  · have h' := not_lt.1 hjk
    have h2 := sl_ge (s := s) h'
    rw [if_neg (by omega)] at h
    rw [if_neg hjk, C.oth h' hj, List.mem_filter, List.mem_range]
    have h3 := (dc_cd s C.hs _ (by omega) (hv.col (sl k s j))).2.1 h.1
    have h4 := ((dc_cd s C.hs _ (by omega) (hv.col (sl k s j))).2.2 h.1 h0).1
    refine ⟨by omega, ?_⟩
    unfold Kernel.wins
    rw [C.colv (uN_lt v _) h0 (fun a => hv.col _ a h0), if_pos h.1, Kernel.has_eq]; exact h.2

theorem Ctx.op0 (C : Ctx k s q cN) {v : Fin (k + 4) → Fin (k + 17)} (hv : Val s v) {t j w : ℕ} (hj : j < k + 3)
    (h0 : Kernel.slotVal k t j = 0) :
    w * (cA (dU k s t) ⟨sl k s j, sl_lt hj⟩ v + cB (dU k s t) ⟨sl k s j, sl_lt hj⟩ v) ≤ chg s q (t, j, 0, w) v := by
  have hk := C.hk
  have hs := C.hs
  generalize hJ : (⟨sl k s j, sl_lt hj⟩ : Fin (k + 4)) = J
  have hJv : J.1 = sl k s j := by rw [← hJ]
  have hvJ : (v J).1 = uN v (sl k s j) := by rw [← uN_val, hJv]
  -- parent digits seen from the child
  have fA (h : update v J 0 = dU k s t) : ∀ i < k + 3, i ≠ j →
      uN v (sl k s i) = dc s (Kernel.slotVal k t i) := by
    intro i hi hij
    rw [← dU_sl hk hs t hi, ← h, uN_update_ne]
    rw [hJv]; intro e; exact hij (by rw [← lb_sl k s i, e, lb_sl])
  have fB {x : Fin (k + 4)} (hx : x ≠ J) (h : update (update v J 0) x (v J) = dU k s t) :
      (∀ i < k + 3, i ≠ j → i ≠ lb k s x.1 → uN v (sl k s i) = dc s (Kernel.slotVal k t i)) ∧
      (x.1 ≠ k + s → dc s (Kernel.slotVal k t (lb k s x.1)) = uN v (sl k s j)) := by
    constructor
    · intro i hi hij hix
      rw [← dU_sl hk hs t hi, ← h, uN_update_ne, uN_update_ne]
      · rw [hJv]; intro e; exact hij (by rw [← lb_sl k s i, e, lb_sl])
      · intro e; exact hix (by rw [← e, lb_sl])
    · intro hxs
      rw [← dU_sl hk hs t (lb_lt hs x.2 hxs), sl_lb hxs, ← h, uN_update_self, hvJ]
  have xs {x : Fin (k + 4)} (h : v x ≠ 0) : x.1 ≠ k + s := fun e => (ne_zero_iff v x).1 h (e ▸ hv.dum)
  by_cases hz : cA (dU k s t) J v + cB (dU k s t) J v = 0
  · rw [hz, Nat.mul_zero]; exact Nat.zero_le _
  have main : j ∈ Js s v ∧ Kernel.occupiedMask k t = Mk s v - Kernel.bit j := by
    by_cases hA : cA (dU k s t) J v = 0
    · have hB : cB (dU k s t) J v ≠ 0 := by omega
      obtain ⟨x, hx⟩ := Finset.card_ne_zero.1 hB
      obtain ⟨_, h1, h2, h3, h4⟩ := Finset.mem_filter.1 hx
      obtain ⟨g1, g2⟩ := fB h1 h4
      rw [ne_zero_iff, hJv] at h3
      refine mask_rel hk hs hv hj h0 h3 fun i hi hij => ?_
      by_cases hix : i = lb k s x.1
      · subst hix
        rw [← dc_eq_zero hk hs, g2 (xs h2), sl_lb (xs h2)]
        exact ⟨fun h => absurd h h3, fun h => absurd h ((ne_zero_iff v x).1 h2)⟩
      · rw [g1 i hi hij hix, dc_eq_zero hk hs]
    · unfold cA at hA
      obtain ⟨h1, h2⟩ : _ ∧ _ := by by_contra h; exact hA (if_neg h)
      have h3 : uN v (sl k s j) ≠ 0 := by
        rw [hvJ, hJv] at h2
        intro e; rw [e] at h2
        split_ifs at h2
        · omega
        · simp at h2
      exact mask_rel hk hs hv hj h0 h3 fun i hi hij => by rw [fA h1 i hi hij, dc_eq_zero hk hs]
  obtain ⟨hmem, hmask⟩ := main
  have hn : (Js s v).Nodup := Kernel.fields_nodup _ _
  have hchild : Kernel.childS q (Js s v) (t, j, 0, w) (Ad s v) ≤
      Kernel.childC q (Mk s v) (Js s v) (t, j, 0, w) (Ad s v) := by
    unfold Kernel.childC
    have := mem_le_sum (fun j' => if (Kernel.occupiedMask q.names.length t == Mk s v - Kernel.bit j') = true then
      (if (j == j' && (0 : ℕ) == 0) = true then Kernel.childS q (Js s v) (t, j, 0, w) (Ad s v) else 0) else 0) hmem
    rw [C.len] at this ⊢
    simpa [hmask] using this
  refine le_trans ?_ (hchild.trans (Nat.le_add_left _ _))
  unfold Kernel.childS
  rw [Nat.mul_add, C.len]
  refine Nat.add_le_add ?_ ?_
  · unfold cA
    by_cases h : update v J 0 = dU k s t ∧ (if J.1 < k then (v J).1 = 17 + J.1 else
        (v J).1 ≤ 16 ∧ Nat.testBit ((v J).1 - 1) (J.1 - k) = true)
    · rw [if_pos h]
      obtain ⟨h1, h2⟩ := h
      have h3 : uN v (sl k s j) ≠ 0 := ((mem_Js hk hs hv).1 hmem).2
      rw [hvJ, hJv] at h2
      have he := C.sing hv hj h2 h3
      have hcd : cd s (uN v (sl k s j)) ≠ 0 := fun e => h3 ((cd_eq_zero hk hs hv _).1 e)
      refine le_trans ?_ (mem_le_sum _ he)
      rw [pt_one hk hs hv]
      intro i hi
      dsimp only
      rw [show cd s (uN v (sl k s j)) - 1 + 1 = cd s (uN v (sl k s j)) by omega,
        Kernel.slotVal_put _ _ _ _ _ (cd_lt hk hs hv _)]
      split_ifs with e
      · rw [e]
      · rw [fA h1 i hi e, cd_dc_slot hk hs]
    · rw [if_neg h, Nat.mul_zero]; exact Nat.zero_le _
  · unfold cB
    rw [← List.sum_toFinset _ hn]
    generalize hS : ({p : Fin (k + 4) | p ≠ J ∧ v p ≠ 0 ∧ v J ≠ 0 ∧
      update (update v J 0) p (v J) = dU k s t} : Finset (Fin (k + 4))) = S
    have hS' : ∀ x ∈ S, x ≠ J ∧ v x ≠ 0 ∧ v J ≠ 0 ∧ update (update v J 0) x (v J) = dU k s t := by
      intro x hx; rw [← hS] at hx; exact (Finset.mem_filter.1 hx).2
    have hinj : Set.InjOn (fun x : Fin (k + 4) => lb k s x.1) S := by
      intro a ha b hb e
      have h1 := xs (hS' a ha).2.1
      have h2 := xs (hS' b hb).2.1
      exact Fin.ext (by rw [← sl_lb h1, ← sl_lb h2]; exact congrArg _ e)
    have hsub : S.image (fun x : Fin (k + 4) => lb k s x.1) ⊆ (Js s v).toFinset := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
      have h1 := xs (hS' x hx).2.1
      rw [List.mem_toFinset, mem_Js hk hs hv, sl_lb h1]
      exact ⟨lb_lt hs x.2 h1, (ne_zero_iff v x).1 (hS' x hx).2.1⟩
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_image hinj, Nat.mul_comm, ← smul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun x hx => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hS' x hx
    have hxs := xs h2
    obtain ⟨g1, g2⟩ := fB h1 h4
    have hrj : lb k s x.1 ≠ j := by
      intro e; exact h1 (Fin.ext (by rw [hJv, ← e, sl_lb hxs]))
    have hx0 := (ne_zero_iff v x).1 h2
    have hcd : cd s (uN v x.1) ≠ 0 := fun e => hx0 ((cd_eq_zero hk hs hv _).1 e)
    have hcl := cd_lt hk hs hv x.1
    dsimp only
    rw [beq_eq_false_iff_ne.2 hrj, cond_false]
    unfold Kernel.moveS
    have he : cd s (uN v x.1) - 1 ∈ Kernel.endsOf k := by
      unfold Kernel.endsOf Kernel.endCount; unfold Kernel.stateRadix at hcl
      rw [List.mem_range]; omega
    refine le_trans ?_ (mem_le_sum _ he)
    rw [pt_one hk hs hv]
    · simp
    · intro i hi
      dsimp only
      rw [show cd s (uN v x.1) - 1 + 1 = cd s (uN v x.1) by omega, Kernel.slotVal_put _ _ _ _ _ hcl,
        Kernel.slotVal_put _ _ _ _ _ (Kernel.slotVal_lt _ _ _)]
      split_ifs with e1 e2
      · rw [e1, sl_lb hxs]
      · rw [e2, ← g2 hxs, cd_dc_slot hk hs]
      · rw [g1 i hi e2 e1, cd_dc_slot hk hs]

theorem Ctx.op2 (C : Ctx k s q cN) {v : Fin (k + 4) → Fin (k + 17)} (hv : Val s v) {t j w : ℕ} (hj : j < k + 3)
    (h0 : Kernel.slotVal k t j ≠ 0) (h1 : uN v (sl k s j) ≠ 0)
    (h : ∀ i < k + 3, i ≠ j → uN v (sl k s i) = dc s (Kernel.slotVal k t i)) : w ≤ chg s q (t, j, 2, w) v := by
  have hk := C.hk
  have hs := C.hs
  refine le_trans ?_ (Nat.le_add_right _ _)
  unfold Kernel.loopC
  have hm : Kernel.occupiedMask k t = Mk s v := by
    rw [occ_eq_iff hk]
    intro i hi
    rw [slot_St hk hs hv hi, cd_eq_zero hk hs hv]
    by_cases e : i = j
    · subst e; exact ⟨fun a => absurd a h0, fun a => absurd a h1⟩
    · rw [h i hi e, dc_eq_zero hk hs]
  rw [C.len, if_pos (by rw [hm]; exact beq_self_eq_true _)]
  unfold Kernel.loopS Kernel.putS
  have hcd : cd s (uN v (sl k s j)) ≠ 0 := fun e => h1 ((cd_eq_zero hk hs hv _).1 e)
  have hcl := cd_lt hk hs hv (sl k s j)
  have he : cd s (uN v (sl k s j)) - 1 ∈ Kernel.endsOf k := by
    unfold Kernel.endsOf Kernel.endCount; unfold Kernel.stateRadix at hcl
    rw [List.mem_range]; omega
  show w ≤ ((Kernel.endsOf k).map fun e => w * Kernel.pt k (Js s v) (Kernel.putVal k t j (e + 1)) (Ad s v)).sum
  refine le_trans ?_ (mem_le_sum _ he)
  rw [pt_one hk hs hv]
  · simp
  · intro i hi
    rw [show cd s (uN v (sl k s j)) - 1 + 1 = cd s (uN v (sl k s j)) by omega, Kernel.slotVal_put _ _ _ _ _ hcl]
    split_ifs with e
    · rw [e]
    · rw [h i hi e, cd_dc_slot hk hs]

/-- Every price is paid for by the transfer hypotheses. -/
theorem Ctx.price (C : Ctx k s q cN) {fl : ℕ → ℕ} (hfl : ∀ r < 4, q.floors[r]?.getD 0 = fl r)
    (hX : ∀ u, X u ≠ 0 → Val s u)
    (T0 : ∀ u (j : Fin (k + 4)), j.1 ≠ k + s → u j = 0 → #{i | u i ≠ 0} < 4 → 0 < dd s cN fl u j →
      dd s cN fl u j * X u ≤ ∑ v, (cA u j v + cB u j v) * X v)
    (T2 : k = 3 → ∀ u (j : Fin (k + 4)), 17 ≤ (u j).1 → (u j).1 ≠ 17 + j.1 → X u ≤ ∑ v, cE u j v * X v)
    {p : Kernel.NamedPrice} (hp : Kernel.priceOK q p = true) (hop : p.2.2.1 ≠ 1) :
    ∑ v, X v * Kernel.credC q (Mk s v) (Js s v) p (Ad s v) ≤ ∑ v, X v * chg s q p v := by
  have hk := C.hk
  have hs := C.hs
  obtain ⟨t, j, op, w⟩ := p
  have hcred : ∑ v, X v * Kernel.credC q (Mk s v) (Js s v) (t, j, op, w) (Ad s v) ≤ X (dU k s t) *
      (bif op == 0 then w * Kernel.budget q (Kernel.occupiedMask k t) j else 2 * w) := by
    have hsum := Finset.sum_ite_eq' Finset.univ (dU k s t) fun v => X v *
      (bif op == 0 then w * Kernel.budget q (Kernel.occupiedMask k t) j else 2 * w)
    rw [if_pos (Finset.mem_univ _)] at hsum
    · rw [← hsum]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h : X v = 0
      · rw [h, Nat.zero_mul]; exact Nat.zero_le _
      · refine (Nat.mul_le_mul_left _ (C.cred_le (hX v h) _)).trans ?_
        split_ifs <;> simp
  refine hcred.trans ?_
  simp only [Kernel.priceOK, C.len, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨_, hj⟩, _⟩, _⟩, hp⟩ := hp
  dsimp only at hop
  by_cases h2 : op = 2
  · subst h2
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hp
    obtain ⟨⟨⟨h3, h9⟩, h10⟩, _⟩ := hp
    generalize hJ : (⟨sl k s j, sl_lt hj⟩ : Fin (k + 4)) = J
    have hJv : J.1 = sl k s j := by rw [← hJ]
    have hold := Kernel.slotVal_lt k t j
    unfold Kernel.stateRadix at hold
    have hu : ((dU k s t) J).1 = Kernel.slotVal k t j + 8 := by
      rw [← uN_val, hJv, dU_sl hk hs t hj, dc_big h9]
    have := T2 h3 (dU k s t) J (by omega) (by
      rw [hu, hJv]
      by_cases h : j < k
      · rw [sl_small h]; omega
      · have := sl_ge (s := s) (not_lt.1 h); omega)
    have key : X (dU k s t) * w + ∑ v, cE (dU k s t) J v * X v * w ≤ ∑ v, X v * chg s q (t, j, 2, w) v := by
      have hsum := Finset.sum_ite_eq' Finset.univ (dU k s t) fun v => X v * w
      rw [if_pos (Finset.mem_univ _)] at hsum
      · rw [← hsum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hx : X v = 0
        · simp [hx]
        have hv := hX v hx
        by_cases hvu : v = dU k s t
        · have e0 : cE (dU k s t) J v = 0 := by unfold cE; rw [if_neg]; rintro ⟨_, h, _⟩; exact h (by rw [hvu])
          rw [if_pos hvu, e0, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
          refine Nat.mul_le_mul_left _ (C.op2 hv hj (by omega) ?_ fun i hi _ => ?_)
          · rw [hvu, dU_sl hk hs t hj, dc_big h9]; omega
          · rw [hvu, dU_sl hk hs t hi]
        · rw [if_neg hvu, Nat.zero_add]
          unfold cE
          split_ifs with h
          · obtain ⟨a1, a2, a3⟩ := h
            rw [Nat.one_mul]
            refine Nat.mul_le_mul_left _ (C.op2 hv hj (by omega) ?_ fun i hi hij => ?_)
            · rw [ne_zero_iff, hJv] at a1; exact a1
            · rw [← dU_sl hk hs t hi, ← a3, uN_update_ne]
              rw [hJv]; intro e; exact hij (by rw [← lb_sl k s i, e, lb_sl])
          · simp
    refine le_trans ?_ key
    rw [← Finset.sum_mul]
    have := Nat.mul_le_mul_right w this
    show X (dU k s t) * (2 * w) ≤ _
    nlinarith
  · have h0 : op = 0 := by
      have : (op == 2) = false := by simpa using h2
      simp only [this, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hp
      rcases hp.2 with h | h
      · exact h.1
      · exact absurd h.1.1 hop
    subst h0
    simp only [show ((0 : ℕ) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    obtain ⟨⟨hz, hl⟩, hb⟩ := hp
    have hb : 0 < Kernel.budget q (Kernel.occupiedMask k t) j := by
      rcases hb with h | h
      · exact h.2
      · exact absurd h.1.1 (by decide)
    have hbe := C.budget_eq hfl t hj
    rw [hbe] at hb
    have hlive := card_live hk hs (dU_dum hs t) (Kernel.fields_nodup k (Kernel.occupiedMask k t))
      (live_dU hk hs t) (fun _ => True) (fun _ => true) (fun _ _ => by simp)
    simp only [true_and] at hlive
    rw [List.filter_true] at hlive
    have hu0 : dU k s t ⟨sl k s j, sl_lt hj⟩ = 0 := by
      by_contra h
      have h := (ne_zero_iff _ _).1 h
      exact h ((dU_sl hk hs t hj).trans (by rw [hz]; rfl))
    have := T0 (dU k s t) ⟨sl k s j, sl_lt hj⟩ (sl_ne k s j) hu0 (by rw [hlive]; exact hl) hb
    show X (dU k s t) * (w * Kernel.budget q (Kernel.occupiedMask k t) j) ≤ _
    rw [hbe]
    calc _ = w * (dd s cN fl (dU k s t) ⟨sl k s j, sl_lt hj⟩ * X (dU k s t)) := by ring
      _ ≤ w * ∑ v, (cA (dU k s t) ⟨sl k s j, sl_lt hj⟩ v + cB (dU k s t) ⟨sl k s j, sl_lt hj⟩ v) * X v :=
        Nat.mul_le_mul_left _ this
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        by_cases hx : X v = 0
        · simp [hx]
        · have := Nat.mul_le_mul_left (X v) (C.op0 (hX v hx) (w := w) hj hz)
          refine le_trans (le_of_eq ?_) this
          ring

end Price

/-! ## The inequality -/

theorem Js_zero (hk : k = 2 ∨ k = 3) (hs : s < 4) (h : Val s (0 : Fin (k + 4) → Fin (k + 17))) :
    Mk s (0 : Fin (k + 4) → Fin (k + 17)) = 0 := by
  refine mask_ext (occ_lt hk _) (by positivity) fun j hj => ?_
  rw [Kernel.has_zero, Bool.eq_false_iff, Ne, has_occ hk _ hj, slot_St hk hs h hj, Ne, cd_eq_zero hk hs h, not_not]
  unfold uN; split_ifs <;> rfl

theorem named_lp (C : Ctx k s q cN) (hq : Kernel.checkFast q (Kernel.groups k) = true)
    {fl : ℕ → ℕ} (hfl : ∀ r < 4, q.floors[r]?.getD 0 = fl r)
    {e5 : Fin 5 → Fin 5 → Bool} (he : ∀ x y : Fin 5, e5 x y = (Kernel.edgesOf q.kind).contains (x.1, y.1))
    {X : (Fin (k + 4) → Fin (k + 17)) → ℕ} (hX : ∀ u, X u ≠ 0 → Val s u) (h0 : 0 < X 0)
    (T0 : ∀ u (j : Fin (k + 4)), j.1 ≠ k + s → u j = 0 → #{i | u i ≠ 0} < 4 → 0 < dd s cN fl u j →
      dd s cN fl u j * X u ≤ ∑ v, (cA u j v + cB u j v) * X v)
    (T2 : k = 3 → ∀ u (j : Fin (k + 4)), 17 ≤ (u j).1 → (u j).1 ≠ 17 + j.1 → X u ≤ ∑ v, cE u j v * X v)
    {W : (Fin (k + 4) → Fin (k + 17)) → (Fin 5 → Fin (k + 5)) → Finset (List (Fin 5))} (hW : ∀ u, IsW u (W u)) :
    0 < ∑ u, (X u : ℤ) * rowE s e5 cN (wF k s q cN) u (W u) := by
  have hk := C.hk
  have hs := C.hs
  have hwf := Kernel.checkFast_wellFormed q _ hq
  have hpr : ∀ p ∈ q.prices, Kernel.priceOK q p = true := by
    simp only [Kernel.wellFormed, Bool.and_eq_true] at hwf
    exact List.all_eq_true.mp hwf.2.2
  have hop : ∀ p ∈ q.prices, (p.2.2.1 != 1) = true := by
    have hq' := hq
    simp only [Kernel.checkFast, Bool.and_eq_true] at hq'
    exact List.all_eq_true.mp hq'.1.1.1.2
  have hk' : q.names.length = 2 ∨ q.names.length = 3 := by rw [C.len]; exact hk
  let net (p : Kernel.NamedPrice) (u : Fin (k + 4) → Fin (k + 17)) : ℤ :=
    (chg s q p u : ℤ) - Kernel.credC q (Mk s u) (Js s u) p (Ad s u)
  have hrow : ∀ u, (X u : ℤ) * rowE s e5 cN (wF k s q cN) u (W u) =
      (X u : ℤ) * Kernel.score q (Mk s u) (Ad s u) + (q.prices.map fun p => (X u : ℤ) * net p u).sum := by
    intro u
    by_cases hx : X u = 0
    · have : ∀ L : List Kernel.NamedPrice, (L.map fun p => ((X u : ℕ) : ℤ) * net p u).sum = 0 := by
        intro L; rw [hx]
        induction L with
        | nil => rfl
        | cons x L ih => rw [List.map_cons, List.sum_cons, ih]; simp
      rw [this, hx]; simp
    have hu := hX u hx
    have hR : rowE s e5 cN (wF k s q cN) u (W u) = Kernel.scalar k (Kernel.rectangles q (Js s u)) (Ad s u) := by
      by_cases hz : u = 0
      · subst hz
        have hm := Js_zero hk hs hu
        have e1 : Js s (0 : Fin (k + 4) → Fin (k + 17)) = [] := by unfold Js; rw [hm]; exact Kernel.fields_zero k
        have e2 : Ad s (0 : Fin (k + 4) → Fin (k + 17)) = 0 := by unfold Ad; rw [e1]; rfl
        rw [C.row_zero he (hW 0), e1, e2]; rfl
      · exact C.row_eq hu hz he (hW u)
    have hS : Kernel.score q (Mk s u) (Ad s u) = Kernel.scalar k (Kernel.rectangles q (Js s u)) (Ad s u) +
        (q.prices.map fun p => Kernel.scalar k (Kernel.transfer q (Mk s u) p) (Ad s u)).sum := by
      unfold Kernel.score Kernel.pieces Kernel.changes
      rw [scalar_append, scalar_flatMap, C.len]
    have hN : ∀ L : List Kernel.NamedPrice, (∀ p ∈ L, p ∈ q.prices) →
        (L.map fun p => Kernel.scalar k (Kernel.transfer q (Mk s u) p) (Ad s u)).sum +
          (L.map fun p => net p u).sum = 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons p L ih =>
        have ih := ih fun x hx => hL x (by simp [hx])
        have hp := hL p (by simp)
        have hl := legal_St hk hs hu
        have := Kernel.price_step hk' (m := Mk s u) (i := Ad s u) (Kernel.mask_spec hk _).1
          (by rw [C.len]; exact hl) (hpr p hp) (hop p hp)
        rw [C.len] at this
        have e : Kernel.scalar k (Kernel.transfer q (Mk s u) p) (Ad s u) + net p u = 0 := by
          simp only [Kernel.scalar, net, chg]
          push_cast
          have := congrArg (Nat.cast (R := ℤ)) this
          push_cast at this
          linarith
        simp only [List.map_cons, List.sum_cons]
        linarith
    have hM : (q.prices.map fun p => (X u : ℤ) * net p u).sum = (X u : ℤ) * (q.prices.map fun p => net p u).sum := by
      rw [List.sum_map_mul_left]
    rw [hR, hM, hS]
    have := hN q.prices fun _ h => h
    rw [← mul_add]
    congr 1
    linarith
  rw [Finset.sum_congr rfl fun u _ => hrow u, Finset.sum_add_distrib]
  have hpay : ∀ L : List Kernel.NamedPrice, (∀ p ∈ L, p ∈ q.prices) →
      0 ≤ ∑ u, (L.map fun p => (X u : ℤ) * net p u).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons p L ih =>
      have ih := ih fun x hx => hL x (by simp [hx])
      have hp := hL p (by simp)
      have h1 := C.price hfl hX T0 T2 (hpr p hp) (by simpa using hop p hp)
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      have h2 : ∑ u, (X u : ℤ) * net p u = ((∑ u, X u * chg s q p u : ℕ) : ℤ) -
          ((∑ u, X u * Kernel.credC q (Mk s u) (Js s u) p (Ad s u) : ℕ) : ℤ) := by
        rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [net]; push_cast; ring
      have h3 : ((∑ u, X u * Kernel.credC q (Mk s u) (Js s u) p (Ad s u) : ℕ) : ℤ) ≤ (∑ u, X u * chg s q p u : ℕ) := by
        exact_mod_cast h1
      linarith
  have h2 := hpay q.prices fun _ h => h
  have h3 : 0 < ∑ u, (X u : ℤ) * Kernel.score q (Mk s u) (Ad s u) := by
    refine Finset.sum_pos' (fun u _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩
    · by_cases hx : X u = 0
      · simp [hx]
      · have := Kernel.checkFast_sound q _ hq (Mk s u) (Ad s u) (by rw [C.len]; exact legalRow_St hk hs (hX u hx))
        positivity
    · have hu := hX 0 (by omega)
      have hm := Js_zero hk hs hu
      have e2 : Ad s (0 : Fin (k + 4) → Fin (k + 17)) = 0 := by
        unfold Ad Js; rw [hm, Kernel.fields_zero]; rfl
      rw [hm, e2]
      have a1 := Kernel.checkFast_scale_le_empty q _ hq
      have a2 := Kernel.checkFast_scale_pos q _ hq
      have : 0 < Kernel.score q 0 0 := by omega
      positivity
  linarith

/-- Slot vectors outside the support clause are valid. -/
theorem val_of {u : Fin (k + 4) → Fin (k + 17)}
    (h : ¬(u (Fin.ofNat (k + 4) (k + s)) ≠ 0 ∨ 4 < #{j | u j ≠ 0} ∨ ∃ i, let x := (u i).1; x ≠ 0 ∧
      (x ≤ 16 ∧ Nat.testBit (x - 1) s = true ∨ 17 ≤ x ∧ ((∃ j, j ≠ i ∧ u i = u j) ∨
        x ≠ 17 + i.1 ∧ u (Fin.ofNat (k + 4) (x - 17)) ≠ 0)))) (hk : k = 2 ∨ k = 3) (hs : s < 4) : Val s u := by
  simp only [not_or, not_exists, not_lt, not_not] at h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · rw [← uN_cast u (by omega), h1]; rfl
  · intro n h16 h0
    unfold uN at h16 h0 ⊢
    split_ifs at h16 h0 ⊢ with hn
    · rw [Kernel.has_eq, Bool.eq_false_iff]
      exact fun hb => h3 ⟨n, hn⟩ ⟨h0, Or.inl ⟨h16, hb⟩⟩
    · exact absurd rfl h0
  · intro i j hi hj h17 e
    unfold uN at h17 e
    rw [dif_pos hi] at h17 e
    rw [dif_pos hj] at e
    by_contra hne
    exact h3 ⟨i, hi⟩ ⟨by omega, Or.inr ⟨h17, Or.inl ⟨⟨j, hj⟩, fun a => hne (congrArg Fin.val a).symm, Fin.ext e⟩⟩⟩
  · intro i hi h17 hne
    have hlt := uN_lt u i
    rw [← uN_cast u (n := uN u i - 17) (by omega)]
    unfold uN at h17 hne ⊢
    rw [dif_pos hi] at h17 hne ⊢
    by_contra h0
    exact h3 ⟨i, hi⟩ ⟨by omega, Or.inr ⟨h17, Or.inr ⟨hne, fun a => h0 (by rw [a]; rfl)⟩⟩⟩

end OMA.NB

namespace OMA.Reid.M2.CaseCheck.Kernel

def w0 : NamedWitness := ⟨.typeQ,1,[2,2,2],[3,3,3,3],2421852,[10092,16860,7308,8700,0,0,0,0,0,0,1392,1392,1392,0,0,0],unpack 20 408 0 0x1fee40006f74bfcf00008cc57f830001bdc2c2b200037b8584f80004660b0918000dee198e500061e2331c100072c4663700015c08c4e800030f1189cb80039623138e000ae04436b4001b30a864200036615a80480062563500840071dc6a00f0015c08c4ed400312b189da20038ee313b3800ae0443b82001b13a864740036275a81e2006a2a3503c3005fa46a0784015c08cc84900351519909180311a33212200ae0443be880191ea86e8900323d56f60000ff002dc380010fe358ff00025506b0ba00006a8d4fbc001a52029a680023a6152ab0000e342a4b40001c681482400038d0a62b800057034bb50000ae06939e0003d50924b40007aa0225f80023a60441d000474c6bd54800d44097a8e001a880af4e600351005e6d80010682bccd80020d056af20008ee0ad57800039615aa18005ab48b535800336010078c8004b9a00d39c8b8920019790401e32006a088009a822e17000654010078c801a82200d39c8b8260003b0840217d00002845bdd0001914201de480037a22dc60001da015b7100087f0201e310002b8400fe2116d58000a180ad9d800775914c920000168298ee00002d05317000005a4a613000a7c514c0b0014b21201d07000e09400ff010f7a4001fe00805f94007f8100213443dce0007f80201d07001fe0400ff010f6cc000e0909e7b000052853cdb0000a50a5b8c000d3824b6ac001a70481f0e2004a2083f1200141a040be5100422041f6e000a0d0205f2880128820fa98006d7811f1d0003ae0a0012b001050400003907b3000105008f588004278900f1880015c2007f1083d2c00050c0479ec003bac287db80000b410f660014b20a1e96002964143960000ae008020a2038f400171c0868a00015c090cf90006cc2a17a0000570242ed4001b30a85a48004ed950b2e0009db2a16260013b6542520003b46a8489000633c908c10006c782114c000d8f04222c001b1e2834500014405066f0002882a0b6400092d04165c000c3c48237000080490094a4021c000280450402000d680a07ce0012a82405e8002550280af8004aa1597e6c00391a3116d8007234408f320f331800e4034125a20d4d1801c803413b620b671800b6b34125a209811803ae43432bb001e1ea8655200471cd0b6ac00787aa16cc8011c7340ac32814718005473423d3004c2068276c5014a3002a246848fc500f930026106814760021fd5002b8a00900000ae11011dc005df2a02328009a3440453000dd2880882000f711002b8a00828000ae11012cca00816000961100fe4004d1a201f38006e95403d50007b8880786008325103bc2a005d600984110084c01705ea013594004ec026372200828000c0469c43c004b66d3881800a15188b0f0012da31160600285340c9820f303c00e4034125a20d4a3c01c803413b620b643c00e4a34125a2097e3c03f043437b24010aaa86f630026ad50dec3002eb2a16c9200855542d91801356a85b2180175950a21e0071e2a11bbc01f043413b6280a23c00e06340f37809c7ca8016ad004aa000553880a195004a94004b088095100174110129f0050c220253201c485404a4c01076a8016ad003d2000553880a195003d14004b08807a1001741100f3f0050c2206aed400f39000c6a201e660083b540367804c208821ec50028f805a38882cc35001b7800e188807915000df80a6f48d3880a00be8da7100c050ea32fc02802fa365f8030143a88155541e600901c806824b441a94090390068276c416c809014de681576412fc090960c68f300e0144110dec0c04c52a1bd8080c423432a0301314a86540203108d0a2024090baa11b84822df3413b6280a204811e1340f3090a69ca802655004a480035e881de35004a47004b0880948a03089101290c01352a0252080667440132a8021c4001af440ef1a8021c3802584404385018448808706009a95010e040333a201b0482610440ffba80144482941441705e800d84803314405b628006c484f9f4400d850067e883906129c40002d00081680225f8000720c0844102222c00016ec280b8e401041180a1208033682352800085a81021fc82d90000235890171c80008d30244210108c044bf00021b7020e8f88041dc216c8000d4a0108820403e10103cc000720c080c9c50193e081bd80005dc04064e2809dc880ca80008730203271404ee4405b2000439850319e6005882008490811b8001092040bc11008a3040654000f1e02087f14020d0401b721014400036e4080daa500414180f9d8807818201e6000f9d8101b54a01782201af108051000228c04041d2812c00807c50200a20012c00100dd4a006c0003d5110021c8001661002f40051f408092d400c631009198400a2000c630201879003970401da210021c00436c08120c4004c39002a004006c0002ad82001814011fc40028800cef05044dc402b6e1000d80056dc0823d22016480800360028e8046bb6283124900018c058a31a0343940016800cae220343940014400cae220016800eda34001b000aac6803865000120021fc881740500009001ab4681818500008401ca488e6005055b8200003c0bbd4340c0c280003600e52440135200001e00c70340002400aaca8121a5000018004d4881d9450013520000060049c340c0c280000580e52440c0c280000500e52446f25282cc9900000245dea1a0000280eda340000300aaca800004052115038aca00000202110d05664a67746233ba3099dd180⟩
def w1 : NamedWitness := ⟨.typeQ,1,[2,2,3],[3,3,3,3],448920,[1488,2784,1296,1296,0,0,0,0,0,0,192,192,0,0,0,0,0],unpack 18 485 0 0x15e280008405887a0006902c42f8003480585640021c0ac27c0009c0561230004e00af6880002a0492640014d0248fc0009c0524630004e00910880002a0402282413a6002e80511c30009ac331ca0006c1189d00003608bd5360023445ea2f0011a22b88d8000c115c2bc0006088fc360001e447daf0000f221b5a00078150c840003c0ad898a800242511678012012862bc012849a8042005048d401e0006646a00d800e42313b50008a1189d9c001388ae24b0015045705440024223f12c0054110ee08000c0a86474001e05623290013da2f335400ba116a6aa0025a8ad9d500211442df9000482a1475400d21508f6a0093ea82955002c0d6c4c0700061288b0480e709431424084c4d40f0c028846a0784003023503c100721199092004508cc848800c0457124200c022b85c58030111f890803008877d100060543744800f02b2ff1c0018117998e4001c8b5347200ba456ce3900a9221981c0028d50a38e40c44a847a7206515414a390250aa07c9c80b1d56f60000b400b70e0003c005ae500004812c7f8000ae0961740000604af7600010805440000018129f7800264054d34000cc04a4b4000120052090000900a65400005a05315c0003900980c00016814bb50000e4024e780007e0924b40003f00897e0006601441d0003300200604009184005a047aa90002d00bd4700087c15e9cc0043e02f36c0007b09799b0003d88b57900028845aa18003cc0ad4d600114090144200390117124002040202b8200c0022e1700022804057040088845c13000c0c0809c1000301000c0116e30000600200604002b842db880029404051040084045b56000480080c6105b3b0007804a67f0000c005338c000600a992400072094c770003900a62e0001c8153104000e402984c00258094c0b0012c00804b080192087bd2000d2010054107b9c001ec05005410000610f6cc003d50279ec000721100842079b600030012dc60008a0096d58004500401d4800a98801a4083f12000d20104ec083edc00042010084083ea60027601013820006020018020f660000c004069080f5880010804051040084041e96000480080c6101e7b0007804881f0000c004408c00060021fa400072010fb7000390087ce0001c8443e04000e4121ecc00258090f4b0012c0080a20800480816920002401017428165c00060050174281626000600109480001e0a84890002405423dc001200a1182000720108a600051048445800288141a28000b42a0cde0005a1505b20001e0282cb8000f00410e000024120804001080503e7000840a80bd00030024057c001802a06e440014463ccc6004361417ce835346000a2356ce30068e22b66d00048115b344001288ad97e00144456c9b0008a22b64480006114c08c01de08a5f920044444f33f0009a223cdf80087111e66c001508879da000f0443cc90022222195d80064150b6ac00438a851c600026040752a047a600204341e7b000642a0cba00069b5065ac00808a82946001e1d41449000682a07c980160d503d0800378a81e72004cc540a3b0010e2a05148007915014ac00720a80a44000a8540519002662a00305004800003022023b800f31501194000608808a6001c2540060a008280006044040b001e62a01fc8000c1100f9c00384a80786002b84402eb002fa2200b45002130015c2200bd0003d95004ec00c488801c2000e4540075000722b4e22a000911a7109000788c458f000a04622c2400c223116060028117981e00b7088180106a51e013b04ad90f00840441542801bc0c4bf1e009ec486f6c00048542d9300044ea16c920057150b646003d8a85b2180294540090a0510f002763405106046ef0055e240c00a0288f00239240f378053baa079860045150288900010a80a2f001145405124001e2a02886004515012a5001c888094f801145404a6400602a01e9000241100f4500348a807a1000ae4403cfc01022a01e7800211100f3900360880799801205403e4a006cf002ca4403cca0051f00978440960a0036f002b84400df806a822154a50006a80cf022003420026110015c000c08800ac80118540053400102b4e203800311a7100c00788cbf01200a0465f8050016232fc0180611197e00403208bcc01205d0440c00835281209d8256c80904ce220a26400de0625f8120674252fc010078221e604803c110f300401e0886f61000485437b0300362a195018072150ca8080528a8654020194540060a05101201ec3405106046e1203cc241950300362a060050144090036120798482a19503cc040028a814406005c5405109000a2a02881802a150144040028a80948e00f04404a45008a2202521801f91010e200120880870e01b05404386000f22021c2808115010e0c02dc880870201204403e4a006c1203544403c0a005112097844096ca00361202b84400d8906f92213cc50006390fb7220031b8026150016a000c08800b4e011844005a300102a0198225f80006180201982222c0006180a01f8400690602b808030c08d4a00017a01014420b640000a20100fc2008b82018b0225f8000cb004075040294042d900014a008f300001c8040b404030c040f30001c200807e140030101950001d40100fc280060202d90003a80a09302005702046e0001e0040e104011a0406540004b00815c1401ce9003fb101440001740203305015c0402220403cc0012c008072140420080510002640100fc2808482018f0200a2000a78040048a006c0003a8440390800fc0800bd000030080721001f81005ac100288002460201c84003904018c040087000c60080841000b41002d01001b0000e40201204004c8400c00400510004f8080361002281007081000d80039c0200d84007e0401d404001b000ea00884a14083b200e2831299c2000c60a0fe0407e0a000b4001404405b0a000a20025844003f0008a1a001b001a8110404200016800780d00090004d0a80a2140006c007986806c140004801290880781403902001e0300a2020001200510040008401bc2222c85033fc80000f01b003402e0a0000d804b04404e080000780018340002400682a00d8500001801402201c8500690800060c0000300480480001603784402e0a00001404b04445f0a06511000002438286809c100000140030680000600d0540210a0000040250440390a00d210000c180000080900902e829e07e21b4a4236b700⟩
def w2 : NamedWitness := ⟨.typeQ,1,[2,2,6],[3,3,3,3],18132,[48,96,48,48,0,0,0,0,0,0,12,12,0,0,0,0,0],unpack 13 438 0 0xa329000605a0a100018593f90006019171000181613e00030561230003015eb60003055e9b000301247e000301246300030121f600030121db0003015c370001815c32800b015c208001815c1c0001815c17800b01003117043001b047ddc0006047dca002c047d820006047d700006047d5e002c0436b400185436ab000c5432100018543207000c56a012001526a00f000726276a002a262769400f257125800f25704d8006247e25800f247d4d8006243b82001854323940065432370006543236400c55e66a803c35a9aa803b356cea803b34043500065402f2800654021a800c540142800b56a078801526a078400a266424802a26642470152571242009247e242009247c749008a43be8801854374470065437444006543744300c55e663903c35a9a39035356ce3900e34049b80065402eb9006540213900c54013b902455bd800018353ef000422534d000183525a0000c352090000c1492d00012144bf000183441d000183406c47aa90006c100221ea3800581400887a7300160179ec00018579d100018101220018479b6000181799b00078901811abc8001205aaf00012240a886a86000c016a6b000c0503c2001845c49000181024200cc45c2e00054102a2005445c13000b415bdd0004810242001845b8c0001815b71000c090242005445b560003c1006216cec00421533f8001805338c001814030800611324800060531dc001805317000182531040018040f084c260009054c0b00180501a2002c43de90002c104d10f73800070401043db300140101620f3d8000214f36c001804b718003014b6ac0030047e24004824020805b107db80009040208009107d4c005b0402681f1d0002210242001841ecc000181024207ac4000c140908015107a58000f0403c81e7b000e41103e00060110230006010fd20006090fb70006010f9c0006090f810006010f660018090f4b0018010e3d0003050d140001890cf90004850bd00001890bb5000481012502cb8000c0404940b13000305091200061508a6000609088b0006050402000c0503e7000615017a000615015f0006157998c0114d00f41a9a3004bb40310042316ce3002a1406904c08c019cd4bf6c0008d4bf240084d1e6fc007850f36c0054d0f3240084d0245028e3000c340b5408f4c0030d065d00018d0528c00f1503e4c01095028ec0013500450048000401404770021540310011b800601004500414004004040b002154040200241400d400f0c0031100bac00611008b8001950084c009d500b500c10004ec006810041400195003cc006150038400795001d40079588b1e002cd88b0f0024d88b090054d88b03003cd7981e0014d00640014c6a51e01789015316c878034240190047312fc78040247985400c442d924018542d90c01e540f140a21e00ded03c502377804cb41e140511e00a2d0a0d00f37802a3403d440095403d2000954055400f450048900f420061100f3f009d50095003cf00062403ce40155403ccc018540367800b54021402440028f80602401b780265416900037e014890036f00315001bf0025517450006a80c0365f809011365f80500f365f80301b365f80101535e600900534019000531a94090522406cc5b202401090064011cc4bf02410090ca80c03d50ca804055503c5028809034b40eb408dc24150d078501440902bb40f3090c7d40438b00954043880095406d4010e1c0489010e180609010e1409d5010e100255010e0c0b55010e080609010e04061500d82402d500850091000a2241809006c2408d505a4000d8906a2400d8500c54006c5009545d140018e4300da710000c0100a225f80007a04028888b0001e8502a30070804c11a94000400406105b20000905012400b88082112fc0008204010806a10b640006a0479800018140708082103cc000820437b000305406140242032a00018040614024202d90001814030c01220078408dc000c010301019500048040c140182007840510000a8101850030c02420198403cc001981018500488036100a20004804090808a100510008a040194012400360002a2406080121002f4001e040310030200d8400a2000d8105410021c005404031001e200784006c0006010181001440048040310030200d840036001381024201384001b001381132502a100018c02a0d05650005a00184415940014400611000fc0060d000d80031102440090c000b4009050009000e1503050001b00483412940004800b51056500910018301204000240078100021001150f45074500c43000078732240394024400006c02a2404900000f0018d000090008d00e5000018012440814000030061100002c011501a5004900000280a890f45072d00c43000009732240490000014018d00000c008d00e50000020124408140000040611024519388f6613d680⟩
def w3 : NamedWitness := ⟨.typeQ,1,[2,2,7],[3,3,3,3],4584,[24,24,24,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 593 0 0x15acb000326b59540064d6b29000c9ad64f0019288b3c00624d4a780064c4ed280309799aa0031ab675400c4428ea8018a847b500495052aa0032a07cd40065403ca800ca805e5006150086a0032a00a1400656b59080094d6b20e0129ad641802535ac82804a51160900c4cc848e030999090c0312b8921006247e2420184ad9c7203110a38e4062a11e9c8125414a3900ca81f272019500f0e4062a0175c8185402139018a8027720375003435ca0003015c640000d29f7800180534d000334a4b4000309482400060a88b0000c250c50001849d1c00030938f40006125da8000c24ac200018294e2000301273c000602030824b400060237b0000da46a50001b48c0600036915840006c225f800198441d000330bd548004897a8e000912f4e6001225abc8000c4b56b80018900c435430003016a6b000302b89200182570b800304ae098006095bdd00030ab718000c24031001845b71000302b6ac000c256cec00184806213248000c2a63b80030100c4262e0001814c4100031207884c26000302981600182404907bd2000304f73800184801a0f6cc00150970b8001892dc60003125b560006247e24003048fb70006091f53000c123d98000c2403103d6200061403103d2c00060403103cf60006143edc0018087b30006090f4b000c1212240018542304001848453000315088b00061208040018540f9c0018a80bd000315015f00062b2fc48009c622c90013880c11e663000c080c41a9a3000c0b5292008615b38c00922b66d0024056cd100482ad9360099100b62d912007054c08c00c22980d002a05301100548a5fb600e01066625f9200c213ccfc006225b4d000214b6910004696cda0008d2d92400be23ced00224479d1004428f37e008811e6b400b22048c1e66c008023cc480138411081e8d000e043d1100602879da009050636079b6002a5003607992017010caec0062a16d5800c5428e30024a847a60079508de40032a0cd980125419740018a832d600615065640032a0a24800c540f930018a81e840049503ce400f2a053d0006540a71000ca8147600315028a40062a02b5000c5405610018a80a6800195014ac00c2a02910012540519003ca808ee00315011940092a0220800c54040b0018a807f20049500f540062a01e180064403060018080c1002eb000c08056a0031500a680060201488016d402490018a80c50022e001828044a006150084c007aa00ee80125401b90021a8033c00315006540062a00bd00065401710030a802ac003150053400c2a0610004ec00302008b8006540105003ca801e600495003a80032a00708028d400c60015a8017a002b5002ac0026a004c801cd400870015a800fc00435001d40146b1164200c4622c780188c4586003090088445848030d88b0600612018c88b0300f12f303c00c35a9478060480c31a940c0184806416c87803c4806316c82400c4ad90180609024625f8f0108900c625f8d804894bf090061297e0603024b643c010696c81805091e615006123cc1e00c447982402088f301806110f31e01812018c0f31b009121e61e00c4405201e6120063409181e60601e242d97800ca85b29001950b64f0062a16c92006542d91800ca85b21803d5030a0510f0060d030a01830237780184846e1800d5079890032a0cac2003541953000c4832a480255060a0288f0030d0511b0032a0a20600f541fa8079bc006340f36c018a81e63000d503cc300aaa0513c003540a26c006a8144480255028830062a028bc015540516c018a80a2480315014460032a028860155403d3800ca807a28031500f3f0062a031400f390061201e6600c5403678018a80c5006200147c02424028ec00ca805178019500a26006220144600c5402238018a80445801950087f0032a010ec00654021cc018a8036f00495030a0184000df80184801bd803150036f0062a006d20065400d980188801b180495001ce0092a0039600c54006fc018a800dc80195001b60032a003660125433280910001aa0181a002c40085400564010a800ab00215001530042a0029a0085400528008a800a380415000b70042a000de0085400198010a80031801150004b0062a0008401854000fc020a80016801150002a0042a0004e0185403212fc05806265f8090188cbf008031197e00c04132fc0100c465f80101d8bcc012030d6a50241812d4a00804b40320b640481e256c80300c6ad9002012d4bf0280c22048c4bf024211297e01806252fc01039496c80a02892d9004005a3cc0380c247980501888f300602111e600401521e60501a443cc09039887980a03910f300c052206d00f300400da195048065432a0600ca86540a03150ca80c032a195010065432a0101ba81850288090306818500c1811b8480c2423701003a83cc06013506542c026a018c06541001920ca8180ad41440a00ca83050144090186828802037503cc28062a0f7403cc24049a07981003540f301027a81441400d502882401aa05101809540a201015a80a214031501442409ea0288180c540510200ca80a20204f5010e24032a021c380c5404385018a8087080195010e0c092a021c08125403609015a805114019501ba00c400288903c480510a019500a208032a0144081254021ca00ca8043920315008714032a010e100654021c1024a80361205b5006c04032a00a208065400d8a018a818500c20006c48092400d85018a801b060195003608032a006c081854006ca018a800d920615001b14062a0036180654006c200ca800d8206150cca02440006390786800b52021500169c042a002d300454005a5014a800b460295001688032a002d080a540012a008a8002520295000484032a0004d00e5400099020a8001260115000248042a00048810540620090897e00006020310048444580003050186030200608d4a0000c056c800018880c4006180c08030225f8000601060401010b6400010080c4016d009040f3000074219500018542d900030a80c3023700030480c2006080ca8000c0414400048a824500c10030403cc000602051000245412e80308024200a20003c100ca006c00031100ca005e80030903080182006080144000c0406200908018200438003010304003600030100ca00c10014400180818401210030400360006020310048400c10006c00300866501e20108c0018c1050a09140016800c2209140014400c22001f8018340c200604000d8006020194060801830002d000c0800480091504ca02430001b000c0822501820030400048009020c140608015300c0800048006041e281e100001e0181a031403080000d80609000120062204900000f00c120214000090061203140000600922031403080000180609018a018400000a030483c503c200b4c00002511120250000018031205500000140912029400000c031203140000080922039403080000020489018a46820cc08ed00⟩
def w4 : NamedWitness := ⟨.typeQ,1,[2,2,10],[3,3,3,3],81628,[216,408,168,216,0,0,0,0,0,0,48,48,0,0,0,0,0],unpack 16 477 0 0x43a88000301860d0000602ff72000180584f8000480b09180009015eb60000c02bd3600018052a44000180a4a68000301247e000120248c6000240487d800030090ed800060198e5000302331b800018462740000c08c4e380006110dad0004b0219080009c0400c081549800240421b70000f08400e002401a804800182313b500018443b8200054486474002a090c8e5003a1210adc00022428ea800d86847b500078d052aa00cc1a021a800184403ca801208805e50042110086a005a23503c40030466424800308877d1000a890dd12004e121ba23800c2421549000f4851c7201b0d08f4e400f1a0a51c8091b4049b8003088078720241100bae403f620109c80a2c5bd80000964b70e00012c563fc000301ac2e800021353ef00026a6a69a0002405273c0000782496800021344bf0001206883a000240d004883d548000f097a8e000a20af4e6001440400620f36c0003015e66c000780b579000150500488354300039096a6b0003c0ab892000600401e10036045c2e000420200f08010822e098003601000622dee80002410018800182001808b71800030056dc40010828084116d58000c00ad9d80039014cfe0000c0299c600018453248000302a63b80006054c5c0000c12988200018253098002402a6058004801001821ef48001501022821ee70000c01006021ed98004501001881e7b0000c053cdb0001e125b8c0007804b6ac000f08803c207e24000480805420090083edc000240402a103ea600144047c74000188800c4000c1000c041ecc0001802018041eb10001202021041e960003002036101e7b0000602207c0001844408c00030087e900006010fb70000c0a1f3800018143e0400030080e4203d9800078087a580048050e580000c121c7a0004e24009101a28000360433e4000fc48024202f4000048285da8001f8900a8205a480012010174405970000481017440589800048509ea000060a139e0000c142520001204804a202448001340847b800090908c10001e0a0150808a60000c0211160006c241d8800024483a38000481068a000150a0cde0002a2416c800060082cb800018905460001e0208dc000360410e0000b44820e800048901182020100023810034201f380023810195000090202f4000a824057c001502cbf900000d197e900013a31184000034622e40004e8802d41e663000f06b5346003c0d00d882d9c6000e4d4c08c00811a196b000183432c4000e468657600198d0caa400311a16e300018342db4000e4685b5600198d0b66400311a00fd40a38c00961a11e9801ffb41974000b46806c5003c180b1040528c005b8205114027c60198100f93001fe081e9600060d03ce4007c1a051d8004234052b0015c680a32003e0d0120000c60a023b800664404220023700024140465000388803c4004208022e0003004045300048880894001991000c8008280060010102c00332201f900100800180201fc8001c440152000c0400fc000540201f3800244403de000cc8803c5002eb000c088044a0003910078a00426000311005e8001822009d800a8440117000d088020a002e91003cc00212200708006c4400a20000c880132001791001d40036231161e00154622c2400ae6c4581800b5101b083cc0f000d8d024083528f00210d024082d90f00108d0240825f8f00504d0f309000c2216c980020542d9240130a85b2300190d0b64300321a1443c00e4342377802e06832a480088d01b0a0084301447803f0482705008118079bc0090240a22400186809528012110030800951000c090129f00092201e900024440222801e8a008c4403d0800c088079f80211100f3c00182200f1000f3900361201e6c00064403ccc00c488024500367800188803050039200147c0180240302800dbc00d82400df802c48800df80011109f08000d5011a0d97e0140109b2fc01804b465f80100728809b41e600900b46813a41a940900c06813a416c809001e680d7412fc090318686f608004090ca8100202a1950180ac5432a02006468654020180d0046a05101200eed08dc2404f9a0ca8180103405f280a20481f82412b2800aec03cc24094920510180163405103001c680948a00691010e200122202114010e1c01222021c30030440438501188808708007910078800870601b09010e0801e22021c0805e4403609016988063500a46001444806d240422802110006c2405a92006c4822ec400d8500348800d8a0041109f08000c7211a0d002425388000648100608008a225f80001d4080304222c0002e82804b4004818025880198235280003a815b200002ea201a5001744019e112fc0003a808066200bd085b2000180047980000188808a200e7081e60002040400828021080ca8000b2020085400be405b20005e050a20000062a0210c01882046e0001401079800006020460406540008202015140270400e4101440001e00803c5001b18054080378201e60006f010030401e0100a20002d00810c201200802880022404036000120880482005a08017a0002404018200510400a200072020019000284012c10021c0027808048400480800d80006c040121002d0400510005a0200f1002102001b0005d0100784016010006c002b0082fa503e5a00a80c0018c0f660a01f9401b08000b4005d0100fca00d8400051002e828007e00370d000d800102204b10000b400621a03d940006c00601a00d940004800422203d9402588000c3003008000480174040008400e4a860c502c4200003c0324340542800b100001b0054120001e00444400024001868078500001800308811a500000c00106806c500000b00088808a50020200000500a8242ed281169008a260000127b3090040800000a0090d00000c0061a016940000080162203914003880000020040d0144a40e9211dc0908740⟩
def w5 : NamedWitness := ⟨.typeQ,1,[2,2,11],[3,3,3,3],2454,[12,12,12,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 11 618 0 0x432cc003142a93001817fd5e001250c57801090ec55003243b12400c90eaa5003243aa6400c90e595003243962400c90e3e50032438f6400c9799aa00645a9aa803115b3aa00645302a80151052aa0045403ca8019100bca00544021a802110050a003450c50900c90ec41c03243b10300c90ea91c03243aa4300c90e581c03243960300c90e3d1c032438f4300c97998e40645a9a3903115b38e406453023901910528e4053403c39019100bae404440213901d1004ee4034682f0001e9918c0007a5b870001e96b940006258ff00006954cc0001a53ef0004894d34000c14e8e00018938f4000624d9b000069315c000624bb50003092b08000224a71000089273c0003a492d0002091fa400022460300036912fc00121441d0003097a8e000645e9cc001916a86000644064170b80018901905c130006256e30001915b710006256d58001915b3b0006453098003054c0b000c04f738001853db300060406407db80018900881f53000a047b30001911eb10006047a58001911e7b0006443d98003110f4b000c042520000c9092d000624062003102448000c108f7000c2423040018108a6000624222c0018900c407620003041d1c0018106c00006041a9400181068a00060419bc0018905b2000304165c000c5054600030414ac000c9046e0006240320114c000c5043800032410740018904020012240f9c0048901b0000624065400189017a000c040610057c001817998c00645e61b000d101906a68c00335a949002515b38c006456cda001915b344006456cbf000715b26c00f456c89003114c08c00945301a001914c044006452fed000d14bf6c00c452fc9005512da6800344b691000d12d9b400944b649001911e7680034479d1000d11e6fc001c4799b001910f46800f443d11003d10f3fc004c43ced003d10f390003443cdb003d10f34800c443cc9005510cb100145432bb00795018c0caa40080408502db40030d00d40b6ac01b3406302d9900201024c010408f4c00504237900215079ec0040419aa00101066840045404300c10197400201040c065ac00c041962001150656400c540650011014a30004105124002040f930049503e28006040f810018503d2c006540f4200185068403ce400c040a3b00495028a400204056a001850158400614053400085014ac01e3405220018501464026140480000d1011dc00344046e000d10119400344045c002510114c00644044a0019101104006440414000d10102c003440402000d100fe40034403f00025100f9c0064403de0019100f5400644035003c30025100c180034402eb001f100ad40034402a3000d100a44009440276000d1009b4003440249000d1008b80034402250025100d40084c00f4401c2000d1006e40034401a7000d1005e8006440171000d10055800944014d00191004ec00ac40132000d1004a4003440117000d10041400c4400f300251003a80064400e100491003180064400bd0019100288003440099003110021c00644007e00251001d40124622c7800d188b0f0034622c30019188b090064622c18019188b03006440c41e6078018d0310018c6a51e01225a940c00d15b21e015456c82400d15b2030034419400c312fc7801094bf1b006452fc2400d14bf0300944b643c00d11e615006447983c01911e609006447980c00d10f31e009443cc6c01910f30f006443cc2401910f3030094437b6001090b661002242d97800890b652002242d93c01890b649002242d91802890b64300e2428878010d018c08dde004241e624011500cc0654c00324195240289065430045403501447805490511b002241440c0309021403cde01a240f36c020903cc6006240f30c04950289e006240a22401090288300a240517804890145b0062405124018901446008340510c0495012a50034404a7c00d1012990034404a4c00d100f4e00344065003d14018900f3f0064403ce4019100f330064406500367802110194049000a3e00424028ec00d100a2f003440289800d100a23006440223801910088b00344021fc00d10087600344021cc019103140190006de00424045000df806110037b0064400dbc0191003660034400d8c0251001ce009440072c0191001bf00644006d800d1001b3009441e503640006a8048d001a100444006540111001620024400564011100153002440054000910014d006440051c0111000d2006440033c0091000b7004440015c00910004b002440010802910003f00844000cc01910002d004440009c029197e02403465f80500d197e01006465f803019197e00806465f8010191031079802406340c400631a940904896a500403456c80905515b200c03456c80100d14bf028064418400c312fc0901894bf00c03452fc0102512d901403447980701911e601406447980301911e600403443cc0a01910f302409443cc0501910f300c06443cc0102510dec20042432a0b01150ca824042432a0601150ca814042432a0301150ca8080c2432a0105090a20240534063023709014908dc0406341e6030115065410062419503028906540408541440a010900d4051024162414401048903cc280a5409500f309068903cc0806340f301061502882406240a20301150288040e240510a0209018c01442412240510302090144080a2405101061501291c034404a4500d101290c034404a4100d1010e2403440650043870189010e140644043830191010e04064406500360901d100a22803440650124002889008900a21403440288200d100a2040644021ca00d10087240644021c500d10087080344021c1019103140190006c24022400d8a01910094003624184400d850191003608034400d810251001b280644006c90251001b140644006c200d1001b0409441e50364000639048d0018dc024400633011100168c0444005a10111000d840244002da0091000b640644002d101910004a4024400125009100048404440009a01910002640a4400095011100024c0244000910291031097e00006240c4222c00018901f0018c03c801846a500006056c80001910310048803044bf0000c0406400c200610b640001810490018801840f30000604065032a00048901940b640012242370004890388065400041406501a20021014400008103140908018403cc00060408500c2008100a2000201019406880304014400100403600019100bd0006440c400610028800181031001840087000604034001b000309019000510006240c400620061000d800181031001880184001b000604245042402130006304505019400168018440650005100611030c0304000fc006040036004110710018c0304000b400c0412500c300610001b00181061000048006041850184006300610000900301000210044436501c4000078088d031402100001b006240004801110000f00a440650000240189031400006004440c5006400000c030900002c04440c500000a02910d940750080c00002514240000601110000140a440650000030189031400000804440c50084000001018903149d8833847840⟩
def w6 : NamedWitness := ⟨.typeQ,1,[2,2,14],[3,3,3,3],6786,[24,48,24,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 506 0 0x5c3b80048ab865000c157082000c0ae0bc003051f7b80048a3ee5000c047d82000c08fabc00301a803c00312b892c00c25704d801848fc4b003091f536006123e3dc00c247ba38018487704003090c8e800112f335400c35a9aa80066851d50030d08f6a0031a0a554018340435000ca8043500315a81e100312b892100c2570b820184adb88401891f890806123edc100c247c74901848f739203091eb10803121df4400c241fa490064bccc72030d0a38e4061a11e9c8063414a3902a68093700195018a00427200d16f600003029f7800242534d000300a55600018948240003124968000c044bf000304883a00060d03043d4700030503043d3980030179b6000612f336000c05abc800302b55e000309018435430009056a6b000c02084800622e1700030103c400c11704c000c0adee8003095b8c000c12b6e2001824061003045b5600060206085b3b0006029924000c0531dc00180a62e0003054c4100060203c84c2600108a981600301409087b9c00120409087b66001204f3d8001849e6d8003052dc6000c125b56001814061006041f6e000602030801820fa98006011f1d0006123d980018247ac40030480c2006083d2c000c04061003041e7b0006021fa4000c043edc0018087ce0003090f8100060a09040f660006021e9600300438f400184867c8003090bb5000612165c000c242c4c00184848900060508f7000612114c000c24222c001848352800309068a00060a0cde00182411b80018480c2010080030281f380060502a300060a02f4001814057c00302cbf5a0018d88bb40031a01907998c00c1ad4d1800335a94900126ad9c60084d5b26c00602b6448003353023001e6a60340018d4c0440019a97ed8018352fc90042696c920018d1e6fc003223cd68003343d1a0012687a220018d0f3fc0019a1e76800f343cdb00366879920084d0cb100049a19548003342db40012685b32000cd0a38c0091a11e980123423790006683d08000cd065d00079a018c04820294600781051240049a0494018601f260018103d080019a079c8027340a3b001e680a7a0018d014d00049a029580183405220018680a32009cd0120001d0a0310011b801202022e000c04044a001828082800e81030800e10040200140807e00030500f780060a010400f0c0030201488018140225004808042600615005e80060a00b8800c54014d0030a81340013b000a08022e00c050043800602008280481400f300688801d400611090a001c2006050028800622004c803c4400870038a800fc0061107ea000ea0084588b090031b11606009340920f303c00c340c20060c6a51e00912061001e62d90f003090308030312fc780244a5f8d800cd4bf030061a1e63c00c343cc3c006687984800cd0f3030061a16c92006342d91800c6806502887802d6846ef008ad079890032a0ca98003341952401268185006d80a23c0302407a8090c03cde018120798c006340f30c00c6814448030d0145e0031a0289200c340511800c680a218018d012a80011201ea200c4403d200048807a28090900f3f0062201e780062403ce40204806cf0019500a3e020120144c00824021d801088065001b7803848029100209005160021203100037e02412006de00c4400d980104801b180315001ce006120037e00c54006d80104800d980311060a05440006a81006800a38020d0004200a1a0007e00834000b40106800138050d97e00c061b2fc00809340920f3004809340c20060c6a50240612061001862d901203095b200c031a97e05003340c200c0c4bf024061297e01806352fc0101868f3006018d0f3024061a1e602803343cc030126879802030d0ca814061a195018063432a0200c6865402024d00ca05101205ad08dc24115a0f30180624195040066832a06024d030a00db0144090604828802024d02aa024300f309054481e604018d03cc04079a0510180c340a201012680a21203cd01440c061a02881006340510101e68087160311010e1c0c12021c280c240438400c4808706040900d82404aa00d000a22421120144100424021c200848065001b09042480288c02090188001b1212490036140612006c10044400d810188800d920309001b1406220036100424006c10188830502a200031c87e34005a10106800134020d0002640a1a0004980834000910286d38800060500c8018225f80003c080c4009111160001e140c1806080302352800060101882d90000309018803020180897e00030040c1009042d900018023cc0000c0412100d840f30001b02031403040654000301018a018202d900018280c300c10018408dc00030203080182032a000901024a0362006080a20000c040628030c0604024100f300048080c50121006040288000c0203140186036200c080288002a040620058800d800010a060400bd000602031003040181002880030080c400c1006040087000c0203080242003600048102040101001440020080c400c1008040036000e020c080302000d8006010b4a07840006300d86830500c20002d003c04182806100014401e0a001f8030340036001888244006181204000b4024020012001e541828060c07820003600f01024a01e40120800090024041b280c100c0200012018010fca0874020180003c32424062806100001b00c12000240064409200001e00c2400024010681840000180184806500c200000602424062806100000280c121e1410e8045300000963c480000c0191024800000a030900000c041a06100000080612019403080000020909018a31822c70962c0⟩
def w7 : NamedWitness := ⟨.typeQ,1,[2,2,15],[3,3,3,3],434,[2,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 423 0 0x263940010627400010570dc0011570ca00115707000105705e001047ddc001147dca001147d70001047d5e00106a010801257125801247e2b801247e2580124021a80146a078601257124201247e24901247e2420125bd8000085b87000095ae50000a585d0000a53ef00039534d000284bb50000a49cf00009492d0001945610000944bf00029441d0002a5ea3800325e9cc00325e6d800125e66c00125abc800105aa1800325a9ac00214088011170b8001040880111704c001056e30002256dc40022404801116d58001040885b3b000414c92000494c77000414c5c000414c41000414c26001094c0b001090120f738002140483db3000813cf6000493cdb000492dc6000892dab0008901207db8003140481f53000c11ecc000891eb10008901200441e9600041022079ec001143f48001043edc001243e70001243e04001043d98004143d2c0042433e4001242ed4001242cb8001242c4c0012424480011423dc00124229800124222c001241a94001241a280011419bc0010411b8001041008003040f9c0022406540012405e800214057c00225a949003056cda002456cd1002156cbf001156c9b0041404c5b22400814bf6c01854bf2402512d92400d11e6fc00411e66c004102c03ced000840500f36c014d0f32402450caec00250b6d000450b6ac006108de400cd065d00041065ac002106588004506564008d0512400c103d2c00c503d0800c103ce402c1028ec0025028a40041014ac01250148801010550051900534048000514090011b800850117000c5011280091010500141024004020020403f00030403de00244029100154022e00104022500204011700304010e0010401050064400f30025400ea0031400e10071400a200104009900504008700144007e00304114001d400d188b0c004988b09005188b0300897981e00916a51e018901416c87803240d04bf1e01894bf1b00494bf0300911e61500490f31e008d0f30300890b64f00490a21e008d08dde00c900b019530012405406549002d01501447805a40f37808a40f30c01240a22401540517801240512401240510c015403d14022403cfc012403ce4025403678025409000a3e0149014001b78032400df8082400dbc012400d8c0144007380154006fc0124006cc01241140440006a804340054c01c40053401d40052801d40051c02d4002dc01b4001bc01340015c00b40014400c40012c0244001080554000fc0144000cc0234000b40234000a802440009c05365f80301465f80100a5e600902440906a502410902416c80902240904bf0242094bf0040891e601c0291e60140291e600c0310f30280310f30240910f301406d0f300c0710f30040910ca80c0290a202408d08dc240c906541004901501950300a409405102410904500f30904a40f301015404c02880c02901442404901440c069014404049010e1c0c9010e14055010e0c08900d8240950240028890524050006c24089003624209003614049003604049001b24055001b14049001b0405104501100018e410d00169407100168c0910016880710016840cd000b4406d0006c408d00048c03500048409100026805500026410d00025402d00024c05500024802d000244115014008897e000081014008888b00008500c004c05200846a50000815b20000a901c014803112fc0004041080210b6400030479800010403004201040f30000e10ca8001090b640010908dc0014901a00a406540004101501280190144000104054013018802900f300028405404a006402880004101501e8029005100020405000d800089011002f400204050022008400a20008101400880210021c002040c8006c000450210014400204050032008400360008101400c80210006c00204114064014c2e10006302e040d400c0005a008040d401c00051006140cc0510003f004040f0000d8008102c004c0b10002d00a0409404100024001040d4014004c0910001b009040700a100012009040d403c038400024038109502500001e01cd02500700001b00490001200310000f009100009005501500001801c405401c00000c032405402400000a022425409400000907340000600c400005024400003022403400000809101d009000000404901d26082a10a80⟩
def w8 : NamedWitness := ⟨.typeQ,1,[2,3,3],[3,3,3,3],145416,[504,804,408,408,0,0,0,0,0,0,96,0,0,0,0,0,0,0],unpack 17 459 0 0xafb60001805a0a10001805885f0000c01871b0000c0161590000f05613e0000f0524990001081247e0001081001a1209d3000700663af00060466382000304663700003046635e000604627400006c45ea9b0006645ea2f000d245711b0006c44f79b000064436b4000305432100009c5609778012f26a0138006046a0108003046a00f0003046a00d8006046276a0006c45eaab8006645e9d3800d245712b8006c44f7ab80006443b820003054323a0009c55e66a800e6456cea800e64428ea801125423da8004c56cee08000516973080005250c509014416a0786006646a078400c646a078200cc46642460066466424400c6466424200cc465fe38004245e663900bd456ce3900e1443303800755428e39016b5423d3900ba5414a39007b569c480004245e608100bd456c88100e1452fc8100b04437b8000755428881016b5423781007b5414481012d5646300000a15bd800018c05b8700012485ae5000033158ff0000c6157bb000028855d500002e153ef0002ec9534d0001f525209000090150c500000624e3d000088a4ca800005884c5700008894c0600005884bb5000088849cf0000d22492d0000d8146a5000093146030000390456100003f044bf0001f51441d0001f524019907aa90006489006641ea380019215e9cc0025805ad0c0002a05aa180016205a9ac00162040319000cc20033045c49000198100c6400330800cc1170b80006605704c00324040109000302000c045b8c00018015b71000408100cc216d58000cc14058905b3b0000d854ce300018014c920000d814c770000d814c5c0000d854c410000d814c2600099094c0b000990500cc20019843de90003181006620033043dce00031813db300096012dc600033012dab000330100cc40033080060107e24000cc0403310006020033041f6e0003301002a407d4c002fa040109000302000c041ecc00018011eb1000409100cc207a58000cc1479ec0019844408c00060043f4800036043edc00036043e7000036143e0400036043d9800264143d2c00264042d24000e1242cb8000e1142c4c0014104252000003542448000a55423dc000a5542304000692422980006914222c000c9041d1c00033241a28000395419bc000395410e00001554100800183240f9c001831405e80010554057c00105565fbf0003345e6630008404010906a68c007e055b38c005d115b3440031915b2fc0012d15b26c004bd15b2240004114c08c0091514c0440018114bfb40002114bf6c0038514bf24005c913ccfc0010d12d9b40010111e744002b911e6fc002cd11e66c003e510f4440016110f3b40020110f36c002ed10f324005c910b6ac002cd502465028e3000ea0423d3003f6541e7b000085419740008f54196b001425419590003c540c6140528c000f05051240012d503e4c011a5503d0800501503ce4006bd5028ec001495028a4001f95014ac003ad501488003cd501464006555011dc001a51011940006150114c000195000c5004140003c44040b000c95403f9000904403f0000094403e70007e5403d5000815402eb000c344013b0010e4400e10003f5400750003f569c454004e45e6078008404038d06a51e003b095b21e0076915b21b004c915b2150019915b2090014915b203000c914bf1e009d514bf1b0033114bf0f000e114bf090001114bf030065113cc150017912d90f0013911e61b0046911e615002b111e6090007110f31b0039910f30f002c110f3030065110b6490035550246502887800ea042377803fa541e62400085419530006d54195240142541950c003c540ac940511e003109051030012d503cde011a5503cc600285503cc3006bd50288900149502883001f9501449003ad50144600151501443006555012a5001a510129f00061101299000191000c5003d20003c4403d1400c95403d08005d4403cfc00905403cf00060440049400f39001b1100f3300109100a3e0032510037e001a51042450006a808d8440009c0044569c403005c465f803005c45e600902104408050018c21a9409018c156c80902dc456c8030011456c8010022441081000f6212fc090256152fc0100be443cc0900be443cc0100be4437b0800055437b030029d432a0800055432a030029d4003d408dc2401f8906540c0017501445014409016414144010018540f30902e8d40f3010066540a2030023d405109006654051030041d40510100665404a4700664404a4500905404a4300d54404a4100424404387006644043850090540438300d544043810042440288901324400d890213441e4940018e4216110018dc00d9500169c00d9100022c00d91079250000810858440007f00365400d9001822222c00029e14027100324200d6846a50000708100cc416c80000cc140289002ce200cb844bf00012701027820040842d90000f4011e600000d8101b22007d840f300018181007650060880b640006085020c20237000214140748801d21019500007c040721400c02001f0405100006e010130d00af0802bc100f30003010403614016a2000b040288000cf8100db5009e08027810051000434040360001174402594006c4002f40002a04027d000d2200630400a20007081009f4003c0800f010021c0024004024d000182003184006c0003d81007e400144001fe04027d0016820033040036000ae01009f4005a0800ea10006c0029a0415c140a984009c0c0018c0c7501001680034910100500051000de44003f000344400360021044002d002ec440024000bc5404f14003440009040006c00150100d0500012002a44403c14023e400540400024008581000210034910570502a61001c230ae9080001e0c750100bc500006c01224400054003444000480210440003c02ec440003000bc5403e14003440000240144240231402a4400001800cc0403c14023e40054080000300858100002c04191000028041910be2501e4900000241020d00001402c9100000c00a950008500000200ee4401a1400000405691022e51879888cdc10e3b80⟩
def w9 : NamedWitness := ⟨.typeQ,1,[2,3,6],[3,3,3,3],307086,[744,1572,744,744,0,0,0,0,0,0,216,0,0,0,0,0,0,0],unpack 18 540 0 0x28ca4000cf0345e60002581a26c0000542d12880002a168284000cf1340d600025819fe40000540cfe480002a067864000cf033722000678193f900012c0c8b8800096061c6c0004b030d940000a8186af0000540b33480002a158f840001512c2b20000a85613e0000a80b09180012c057b440001512bd6c00015015e9b0002580a52d800096052828000150a93de0000a8129a90000542939080002a049264000150a48fc000150124630002580910880002a0487d80002a0243b60004b0198e500012c0cc704002e806635e0004b0330bc0000a8598598002b80cc2180002a1627400015c02f5250003c01003608f513000f0015c3b8002880ae1b80001804009022e194002880570a60017a02b83800055815c178004980ae0860015f04f74a00078020048107dee0007e023eee000060500ba083ee500057011f698002ac08fae000156047d5e00126021b5a0001b150c840001b0a8640e0001256a012000d21350084000189a803c001bc4c4ed4000d8262769400db12f552c001f897a7360009c4ae24b0015025704d8005a127bd5c005d093de96000fc49eda7000d8247e2b800ba123f12c005d091f54e001b048fa9b000d8247ce7800ba121dc100042150c8e8000d8a864728006c543237000362a191b2003615011720018631e66a801e002b675400cd810b77e000d8a85bad000095414aa8005d2a07cd4002e95010d4000d8a808688000c5403ca800542a010d4005895a81e2000fc4d40f08012c266424800bd12f55250004895c4928036c4ae248401682570b8200ea127bd2500b2891f892803c048fc492002a247e24200a2123edc1006c091f3824018048f8e9200c024046263ccc720019156ce39000a1a01e1c8063d50084e40492a802772024c54036c83cc1020150256c881023d121444080829508de04020aa82890201b654006b106f5aadec00007c816e1c0000b42b66c00004f95ae500006e4abdd80000c0557540000d80a7de00041a1534d0001f7429558000150149680000a84a41200012c24ca800002d0262b8000168930180000b40976a00005a149cf000012c2496800034e51a940001dd0897e0003ee8441d0001f742019821eaa4000bd02043221ea380003f02f4e6001620179ec0000542bce880002a14029443cdb00007e14004843ccd8001a415ad0c0001e02009611abc80008402d5ae0000a896abc0000544b5430004b025a9ac0019e12b8920012189020110b85c000888100f310009c11704c0023d02b7840000a815ba7000054280a9885b8c0000d808052885b71000390080630800a808b6ac0007501015f10b6760007c854ce30003600802d084c920001d42a63b80019e053170000cf12988200067814c26000c484a60580062414f7a4001891200062002e821ee700033604f6cc002c4027a580000a813d1100005408052883cf60000fc29e6d8001c824ba0c0001e025c640000a892e17000054096e300033c24b6ac0019e023f1200121890132100174107db800126020030207d4c00366023e040000a811ee7000054480a9881ecc0000d8080a9881eb10000d8080630800ba083d2c0006c0101f8103cf600030051023000360087e900019e243edc000cf021f3800067890f8100033c087b3000624243d2c003120217a00001b090bb50000d848597000174142c4c001260212240000a9508f7000054a84530001742401b040445800174141a28000152a0cde0000a9505b20002942820100019e540f9c000cf2a02f40006795015f00033cac4592000d615a9a30022e0a0172c16ce3000baca05541130230011b020109413011000af9a97ed801070d4bf24008586805d101e6fc000d8287a2200186043cdb001271a1e648010b0d0b7180002da85b56000bed4045ca051c60009c3423d3001a42a0cb58002fb50528c005d3a81f2600477540f39000422a051d8005e35015cc00132a80a5600178d40519000422a0240000d985011dc0022ea808dc000e4140414002c1020205800a45500f0080201000630100fe4002a6a807e0000a20403d50001b2a03905003c30006c2203755002eb000ba220109801699502d328009d80066110041400174a801e6001895400e1001172a004c8002e95001d40045cabcc0f0017435a9478015f120277c16c87801ac52b64360116895b2090052c48142304bf1e004234a5f8d801f6252fc2400910297e060117011e61b0046448f30480122043cc0c022e0216c9200409501d1281443c005d0d08dde00d14a83cc4800cc5419530002baa0ca92005b350511e00999a8288180037d40f378034e2a0798c002dd503cc3004cba8144480024540512400e7ea0288c003bb501443004cba80331400f51000608801b1400f48000d8880691400f45001bc4800c1000f420006048079f801505403cf000091201e72006d9500f330010ea805d1000a3e00384480291000245400df801e022006de002e95003630014aa800df800ea54006d800182a003660029550eca28090c40006a8052e1a0007e0032950002700434a801b1097e01c02044cbf006021c1407d843528120238156c809020012006c40072c601fb084bf024021c2a5f802002814798030021221e604800a050f30040050286540600d85432a0200362a19500801b1501e0281440480a68d02162811b84810a4d06540c00eda81e0140093180a20480588503cc2415dea81440600a25405103000f2a021c3807809010e1402e8a80870800722400d8a0087060144240438100452a01925004988005112026a2401b0900fc2a05ca4000d8902c712006c2801995001b1400cca849d940018e41f146800c62005c541ee4a04201000020469a248000fe004a5400079002e2b4e20000ba010292111160000be0500ba18037020090c235280004ec04029482d9000011804015c801288802430897e0002370101611002c010b64000408023cc000067890265100312103cc0005090202be5037b00002a02017a5001e6405b20002c1142880000151a014720090c2046e0001cb041e60000150a03f3101950001d28203125001b640042c405100007d40805e9401fb1004d4100f30003d202016fd0020a401440008100403f9a008dc8018c080288002868100a52001b0000cf09012c10012c1002f40008102014a400798400708400a20006fc080a088012608010e001620100a52002342001b00013e02010e200348200288003480407ec40093040036000b10081080800f60800360016f81052b2809a8400063008581a00ec50005a000ae22032c50031e8000a2005e81401d8a001450000fc0012068006c000ba44046e800240c03a20800168001b0100090006e4a81061401d118000d800a50501662803ab400012001aa02024a500756800240c033c0800048024301045c28119a400960623ce880001e111a20808a1400662000036005b890001500174680009005d04408528003c0c0195100001e00a8010000c002e8a805d1400cc1800012004b01024020045c200001802c40204ef4002a060141080000300b7c080001600125402e8800001401aa241e9ca065a1005c7180000498240900001402b2880109400000803608805114008a20000008088890062284b2422b5d2233f900⟩
def w10 : NamedWitness := ⟨.typeQ,1,[2,3,7],[3,3,3,3],7830,[24,36,12,12,0,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 347 0 0x5970a80197b2e090032f658ca0065ecb16400cbd68a10018faa8c20031eedbb20064ce877000c79d0ec8019389a21001af130e20035e25b1000cbc4a8a00197890040062f11ca800c5c36b4000c786420003130c81c0062617ad80064c2eef000c9d40270030fa803c0032f5006c00c3e276a0018bc4ed2803d70ee080031e1dc040063c3239400c78646e001930c8d900326187920064c3086400c98603a801930bec50032617a120064c2ed6400c9cbfc70007709cf00031e01ea200c3c03d2000c7807a28048f00f3c0061e01e720063e8ca4000c0d0508001819e1900030337220006064fe4000c0c8b880018198e080030331af0006062740000c0ae14c001813dc98003023ed300090436a2000ca86456001950c7b00032a18f1800654310b000ca8613e00195a8042003131312a0032625b940064c48ea800c9890250019311cf0006262332000c4bd3a7001890c8d90032a1736a006542e01400ca80641e66a8024085bf0800d50b7d8001aa16faa006542db64006a85b5c000d50b6b50032a14754006540435000ca80867000d500ecd001aa01a3a0035402034006a8032e800d5a81e20061200d07998e40f0a1471c80c5423d39006a80c41e60810304ad91020a890a2204092a11bc08095414481012ac8c60001898f0400031318f800060627d0000c0bada0004896f60000c0adc38000c25b360000c4b5ca0003056684000602c7f800062585d0000c2abaa00078554cc00030aa4880006154400000c4a7de0009054d340012129048001214e3d0002409950000189315c0006126030000614bb500018294e2000309273c00030249680006146a50003c48c06000185158400031225f800240441d000480bd5480048900c400611ea3800180bd398009016b43000302b8920012240910b85c000615704c00480803216d5800062ad9d8001814ce3000602984c000c05302c001849ef480030901841ee70001853db3000f025d060006047e2400244812207db8000c28fa98009011e960003023cf6000604408c0018087b30003010f4b000612165c0006142c4c00240844580030107470003020c0600060622ff00080c45da0018500d23ccc6000616a68c0010ab668800a45301100388a5fb6009114bf24009025b4880161479d1000c887a22005910f36c0030a1e648012142dcf0018a85b68000d50b6ac0056a1471800f5423d3003ca832d60007503e4c0026a053880065405610009a80828007810102c00aaa01900100800f0201fc80095403f000182807ce0019500f78001ab1162a004040610d4a3c006056c8780244ad90d804894bf1e00f1297e3601224b646c01048f30d803910f31b00d0216caa003542d930006a85b24803750a21e00c2a11bbc01e541956c009a832a4802550511e00c2a079bc025d40a26c009a80a2d80075012a8003120254a0062403d2000ca807a2800d500f420032201e7e0065403ce400ca80799800d50d7a0364012180035404204000fc004ad3880e048997e01c090b2fc0180615a94090544807c16c8090094807c12fc0907d486f60601950ca80c032a14404819d423709039a8288120bb503cc24206a021c2806540288900ca801b1204951b3a02a400063908468905000081114880a20100911600006040b1007846a50001502b640000a240f1006044bf0001d0204842d90001e0201840f30002d0206080b64000c0a07880182046e000181065400180204940510000f020548036201e600108100620144000fc1012400f10051000b40806500360000c880c2002f4000c0812200288003008043800a8100c800360004810051000c0201880036001502003600300422280d900018c01b1a019400c8000a200f05004a00c40003f002468006c0055102480005a013810009000d2a079403c601210001b00180802500c200009005a0407a0048c03c20001202281078a066400f18a7a80001e17a02011400c80000d804890001200aa206d00000f0061a000180045400024018a8154000018048080c5004a0018c00003015021f94162804e300000977d48000020095020a1bc239849b720⟩
def w11 : NamedWitness := ⟨.typeQ,1,[2,3,10],[3,3,3,3],3098443,[8976,11088,8976,8976,0,0,0,0,0,0,2112,0,0,0,0,0,0,0],unpack 21 646 0 0x9fe400010805875100035a0968f100018c096159000108094a910002d6092c3100018c012499000108099f90c0000305956a0002100598e08001081198dc0001081198d78002101189d000035a1189c7000108115c29800042111f6980014a110dad0003ff05005ac102a930015a804228f0010c206a01200094846a00f000d6846276a00042046276640021045e9d3800108443b838004a4243b82001398243b80801a4c243b7fc004a4243b7d8004a424323a0014a0243239401944243237000108243236400840242e6a40008426230f8004204622eb80021045e66a80164c45a9aa800b78456cea801f1045302a80143c440100140a3aa00ad401052aa0005ef5010d40012911010c8001ad11010c5000a51100f2a006931100bca008c4110086a00693110050a008c411a81e20004211a81e100042115c49280108110efa200021090dd11c035a090a38e406686500f0e40ad41100bae410def10084e40e3a71004ee408c4117982040ad4116a52040a0e115b22040d05114bf20408c4110dee0000161508de04002c150512040c3129001ac41e33b1918c00032a056f600000a8016e1c000638816b940004620157540001080554cc0000d8014fbc000e24854d340009cc054aac0004e605482400029585431400011a0538f400056f8532a00000fe81315c0004bd012ed40008788524b400019e011a9400026109180c0008940512fc000d8a8510740009cc057aa9000108110094840014a0800a5011ea38000108040252107a73000630016af2000108016a86000672116a6b000210015c49000108050021040029408005281170b80019c8040042100042011704c002e68040462105b8c000108015b7100056a0100d684000c6085b56000252055b3b000672054ce3000420054c92000108014c77000108014c5c000108054c41000108110052841309800262805302c002b5004f7a40004202401ce100094810f73800094804f6cc00220804b71800084004b6ac000840047e240004202400841000e7020014a041f6e00056a0100108407d4c003288040462101ecc000108011eb100056a1100d684000c60800528107a580004200479ec0019c804408c001080043f48000420043edc000420043e70000420443e04000420043d98002b50443d2c002b50042f40000420242ed4000420242d24000630142cb8000630240339080b13000063050a560000840109480006408909120009fd89005ac2000210408f70002100108c10003288108a6000328890110420222c0003de041d880004a4241d1c001104241b000004a4141a940004a4141a280008c42419bc0008c414018c0805b20002418105970002d60100d682015180006b41414ac000bdc2411b80003de2410e0000b58241008002bd42400630803e7000882010040fa00dec0004308406c00005282406540005281405e8001ad024057c001ad026232300039c46231a0011884622ed0001444622e40011884622db0012cc4622d20011884622c9000cd845e66300001835a9a3001188356ce300000c456c9b0008c4453023001428353011001188452fdb0008c4452fc900118844b691000048443d23000210443d110019d4443ced000804443cdb0010c8443cc9001188442df3001ce0142dcf000974342dc6000ca2042dbd0010c2042db400293a040e196c0b6ac002352100dec302da2002496042d9900506a140462140a38c0003f0d01e6c3023d30029a21419740019c804196b00180014046214036339014a30020188414490004201402891403e4c026300503e04009cc0503ce40139801028ec008100501584008c585014ac00c720d01464013980d00840400480000948140477000ce444046e000ad44404650006b444045c000ad4440453000bdc44044a000ad44404410006b44405bc900105000110410102c007d0b100daa4001080401008004ac4100fe4006c8b1015ea4003f00006510403e700204ac403de001b22c403d5001d32c4068d1400f0c00ce71101a4c5012b11000bac0018c0100a44002311100894002311101e6c500213003a4444017a0008c44401560008c444013b0065d6440129000472c4011700131444010e000210440105001c5c4400f3000ffc4400ea000ad44400e10025204400bd0002944400a2000210440099001c5c44008700073844007e000ad44400750025204622c3c002104622c18008c4440af5107981e003180d6a51e0105f116a50300084115b21e01314115b21b0061f915b20900507115b203002b5114bf1e016f2114bf1b0061f914bf09002d6114bf0600231114bf0300948113cc1500118912d91b00010912d90f00129111e61b0057a911e61500231111e609003de110f31b008b3910f30f0056a110f309004e6110f3060056a110f30300948110b64c0065c090b64900c08090b6430040a0900d685002628c08dde002c5890655e0027e090654c00722090654900bc60900b58501447800b00041440c00420240f37803a70540f36c00b58240f31801de8240f30c038b8240a26c00a50540a224004d0240a20c007e8240516c01810240512402418240511801a20340510c038b804018c14012a5000e7110129900252150010850037b1000f51000420900f480018c11005285003391000f45004200900f420015a9100f3f004c51100f3c0018c1100b585002521000f39004620900f36001de9100f33005491100d9e006931100a3e00ac39100a3b000a51100a260017b9100a2300231110088b000a511008760017b91008730023111006de00693110018c50014880010824014580014a4400e04004a44400df802d1e4400c6140037b00273110036f0023111003660017b91003630046211001d10012911001ce000841100420500072c0094844006fc008c444006d8005ee44006cc01188441ebe1411b784020be0c001aa06b9ee10014a002101100147001a21100117002ec11000f3002ec11000cf005d811000ba000c611000b7004621100087005d8110006300344110003f007fe110003300214110002a0040a1100027007a611a7100c01bc11a7100402731197e02001081197e00c02839102b5041e600901290340bdc100129031a940901bd8156c80904620456c801007bc441587104bf0240ce40d4bf0040441111e60140127911e600c017a110f30240441110f3014018a910f300c01dd110f3004044111004802037b04003c81437b03006e82432a03010285432a02014481432a01020ca5428809001deb404620c08dc240111a906540c03020d004a45005ef880510240b812505100404288500ec05014c1a803cc2402940503cc04067a8502880c010809028804042889014424067a8d014404067a8501291c03391101291801ef11012914048311012910010811004204004a43011882404a420035a4404a410120c440438b000844404387015a84404386007bc440438501ad04404384004204404383015a844043820035a440438101ad04401081400d8240a5c710413a4002889032672402885007bc4402882001ce440288100ef444021c900a5044021c5007bc44021c2001ce44021c100e7044088214019c84001b09023732400d89062efc400d85010804400d82001ce4400d81017b844006c9017b844006c50110444006c20025244006c1017b8442d14700018e431800d0018cc00ae110018c4026a110016a0002c1100168c01e211000b4400c61100026402121100024401d01100022c00c61100021c00161100020c0016110c600500008106f60440007f008f0440007d005d8440007b006304400079006e0440002100688440001900370440001500478440000d004784402c41000ce4129c400034a404061f90018c02222c000162c14053a100118830045c080273011a940001188056c80000a084407bc10014102009cc044bf000103e0100efa400504080118810b640003204047980000210440b389000828203cc000483c0402e6940376e202d90000b581404518c00e5a2004a40408dc0002aa0101d90101950001f48040684140324020023c04051000070c01021585011880801fa0100f3000349804019e14025e0200a2000451804043f9403fa820044c0401440016768100d80004e611005284003180800bd0004200101a0a4003ff0400a2000a50010162c400108080084010021c00349804050710006c00042001008c440039c0800510006300101ef0400108080141c1000d80028bc0405ac100084020031804001b000f360102b685036e7100cfcc30006303e8e484005a0007904405ac14035e24000ef4c024181000510003180409cc0c000fc0046201000d8002ec11031c840084c04000b4011ca01017405004620c019c810001b003ab004010e1400048008101102748500c721000c601000090053880402d61400021002ec110bbb05016f21004e60300007873893a405ac1402310400006c0073824008410000150016b0d0001200bb01103ac8400003c01080040003001a4c5406b4140084030000240231024046214033904001080800006008820102b50500bf210019c8200000c018c00403991400002c028011008405004d0100000280084090e91050206fb00ab9330000092e1581400006002104400005012384402311400000c00420d01494500294100000080006090240c500294100010830031e0800000400c60500ff051f1bc28a033b91c4c460⟩
def w12 : NamedWitness := ⟨.typeQ,1,[2,3,11],[3,3,3,3],636708,[1944,2946,1014,1014,0,0,0,0,0,48,930,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 19 386 0 0xb2ab8000cf4eca4200033d3973f5001d15e5c9140074578c628000cf5e2c7a00033d769ffc001d13cb4ff000744f0bea4000184c2f3d00006130bb44002014c2e65000805398ebc001d13e6382000744f98dc0001d13e635e000e88f00c91689d00000543e273700057d789c70001d75ea013800e88fa8042001d13ea00f000744fa8036003a23e276a000c79789da5001d75c3b80800ee8f0c8e8005af4c32394016bd30c8d9001bf4c301d4006e530bec5001b94c2e6d40074530b805001d14ea0788008657a81e1001ef5c37448005f530cc0e000284c04aa000060f00f51001b33c03d1400d98f00f42001833c03cf000e28f00f39005313c04a4800060f00023000181e1d440007d41860d0001cb05a3c4000f9014a910001f505253400072c12c310001f51627400000a910dad0004ed8436a2000366188e78000f94623320003e517a74e0031e45705380074510c8dc001ad2430f24006fc90c219001bf24301e0006e490bec8001b9242f4240075c90bb59001d7242e6e00074490b808001d125e66a800bb315b3aa002ecc400dfd028ea8016741010da001d14404350001091010ce000e8c404320003a31010c2001d14403c84003f7100ed90002a44035c4003f7100d290002a4402064000611006690001844012f00006110030c0001846a0786000a91a81e0803ea443be860006097998e404b4c56ce39012d310a38e4096915e60810165d15b22040694c437b7e0006090a2204056724237810007c9918c00009f163c1000027c98c7c0000750627d00001d4975b40004e915bd80000cd816e1c0002f405b3600004ec16b940002f4159a10000ba0163fc0000f92585d00003e45575400084315533000027c1524400009f153ef000289854d34000a26152090000624538f40004e924ca800004ec9315c0002f424c0600004ec92ed40002f424a710000ba05273c0000f91492d00003e491a9400084304603000027c9158400009f144bf000289891074000a2625eaa40007d4900f3047a8e00021905e9cc00261c16b4300018f0571240007d49007bd0007ec800f3045c2e00002a05704c002e0815b8c000036056dc40000d815b5600022b056cec0008ac14ce300038a053098000fd814c0b0003f604002420f7a40007445007ec8007ec43dce0001ef04f6cc00261c12e8300018f047e240007d49007ec8007ec41f6e0003ea047d4c002e0811ecc000036047ac40000d811e9600022b0479ec0008ac1102300038a043d98000fd810f4b0003f6042f4000012010bb500004804014ea02d2400050410b2e0002a7942c4c001926109cf0002fa042304000b22108a60002e094222c001a0a1074700037e04180c00028e105b20000240410080002a0903e70000240405e80000901015f0000240622ff000b47188b900000f45e6630007f91799440003044011ec1a9a300066c55b38c001fe456cd1000ca315b26c0000f453011000be310f44400295c42dcf0006c010b6d000bd9042dab002f7d50b6640016e0400f1d028e30002ee508f4c00b101419a10000cc1065d0000f0140f39000ca95028ec00227040519000ca85012000030ac4046e00049f10117000127c40414003ca810102c004c9c401ef40040200255c100fe40047a4402494003f000228c100f9c004564404384003de0010bc100f54002d4c403c3000373188b150008745e607801ee510277906a51e00117056c87802ac715b21b002f1452fc780303114bf1b002c144b646c0045111e61b00213443cc6c010e710b655003c6042d9300009010b6490067b54237780204090655b000d154195240118490511e00084540375500f3780153c10289b002795404a94007ec9005354007d5000f48000842400545001d14003d14002a0900f42000184401e94003cfc00108900f3c000124403ce400378900f330010fc4028f8003f710037e0012ac40f42502a3640059d30006a8034a41000cf0009944000fc002ad179802404d8c40859c1a94090039055b202406d3c52fc090440510dec0c05492432a0300f0050ca80404801403cf5003b620237090007c50510240c12240d2f500f30902f409010e2000244404387004091010e18000c4404381002d1100a2240304c400d8901b67107819410df900018e4093f34006380002110016a00010442cd05000081093c1100020000184405972222c00025ec50269480258c46a500007920405cd2006b7112fc000501c100c788012f042d900010cb04009c103cc00077e81020dc80b640007111407bc102370001de810654000f360401fb500b8e200024101440001e48101ff8802100403cc001455040a200054fc10129040144001fef040360000b7710054d000bd000315040316c00288001de810075d000558800870008a3040127c001b000159c100438800510006a804008440015f2000421000d80033e41001b000fa204115b502133400f0030d3ad10006304f8901019454002f500014400e7614040840070230003f0017945000d8004164404f84001863006d510002d0075901019454002e8c0006c0177304001200201910162d400618c020ac40002402bb004226e501167400007802d00d007f940001b00a41240005400079100012004bd440003c01d6d10083540000c00012440495500002400c00100109401b61000006004fb0404ef50025840039c300000c0357c10caed409c250066c0c000024d6aa1400001004f51007d54b1c6c820d8447158c0⟩
def w13 : NamedWitness := ⟨.typeQ,1,[2,3,14],[3,3,3,3],1252,[4,8,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 511 0 0x4c7280028663820010331af00061985980042c4e8000205ea2600202b877000855c370004280845c3280040ae14c00205705e001c27ba50002100483ef7000611f770004280841f72800408fabc0038436b4001035009000897aa960044ae24b00224f7ab801127bd2c00691f8ae00448fc4b002247ce780112191d0004901200231e66a80102023028ea80102021a8005100bca002a80435002457124a0112b892100895c2e080449ef4940224f7a4901123f12500891f89240148fc48402247db8201121df4400890118f331c80250a38e404680427202c69c48000a2f304080915b2204088851102025413a000d620a45bd8000102d728000814fbc000c0a69a000624032255600008520900008a5da80004524b4000428ac20001244bf00030a20e8001817a8e000c480a87a7300070bcdb000215e66c0010ad5e4000856a86000c0b5358004040c42e1700020404400845c1300080adc60004240442db880020404400845b560004080885b3b00082a64900022531dc0010298b8000894c410004480884c26000c0a60580082404400843dce000409ed98006040141e7b000194f36c001125b8c001012dab00084810801083edc0008101d03ea6001211ecc000848f5880042404400841e960004081081e7b0004087e90002243edc001021f38000890f810004480840f66000c087a580081438f400092176a000410b2e00044858980022424480018211ee0004908a60004484458002241a94000820d1400089066f0004482d9000124165c000920a8c00041046e0002082010005140f9c0018a02f4000c1015f00062bccc600435a9490010ab6718010d5b26c0040a6022001352fdb0040297e4802852d92400868f37e002443d110009a1e768008d0f36c00c68799200a442d9900102015028e30009a043023d30008a11bc80045065d00042809400980a51801450516c004a82892003140f930030a07a58008d0618079c80041028ec008680a7a00134052b003aa0291000c50146401a280900009140280044011b800c0808b800104044a0018a020a00241030802010008100fc00020807bc0030403c30012201758005100a4400608044a0044402130022a00bd00045005c4002a8029a0020404800276004040117001aa008700081004140168801e60080400ea0028a0070803c1002ac004a801440020400990052a0043801450128003f000d1001d401e280307981e0046b528f004a40582d90f006256c86c022204216c8240102b6406008903e097e3c00c94bf090088a5f81808247986c01123cc1201891e603002887987801043cc2402a21e60c00410f303010085b248042409a0510f0033412a046ef000a41e624022a0ca98014902a8032019524008206d01447801920a206008905e8079bc010d03cc600ca81e61808540a22402aa0510600890144c006480a2480954051180312028860209012a80024807a88025403d2000a201e8a018900f3f00448079e0022403ce401920240028f801920144c004900876002a8036f00344014880092006fc01910036f0048801b30012400d8c01120037e0089001b60024800d98024438a07100b18003540fc1000ff00688005b80844001bc04aa000c600510004b00c88002100554000fc011a0006600d10002d004a800150054414a00013805340583cc01201b4088006c01d0d4a0480c50260b640480e9026005b010425f81202152fc0102221e60481050f3004086865410012432a01008a01d028809015a11b84818d065410022832a06022407a002c051024104828802042413a008c01d007984808503cc0802481e60206240a203009a05100808d0144240ca80a2060334051020192028808185010e2c04880870e0224043850122021c18089006801b048071012001444828900e000d8481290051180448190003624104801b0a024400d81012a003648089001b14048800d8202440da03100018e42c6800b500154002d1009a000d8805500048c04880024203440009903a20004a804d00024c066800124035400091039a00041805507280004083910001fc02a8000f602540002100a20000c805500005402a80001a01469c400020201400a4445800041404601880308d4a0001015b20000488090041006112fc000402042010216c8000604798000102014010401440f300014081480b6400062804c039011b8000850210031019500018204501040084051000040809400980a2010201e600050404a0208008805100014101a80c2006200a200080404800c800d800022808800bd000828090021004100288002020240084010400870008080500090041001b0001020320062002880020404801480288006c0010100a00720082000d80040414a04100998003181ac10328024000510090a0130003f00b0a001b00091022001302820005a00c0408a000480021410a00cc0808000d80281012802401020002400c040ca01500d08000480481066813c00a60000f1012404a0000d8044400054011200024021104a002200003c0102025000030010201300c400004804041280108000060080805404a008200000c020203400000a02121250248030c00002478280000c014406800000a022400003011a02400000203120440000010412cd228a22300⟩
def w14 : NamedWitness := ⟨.typeQ,1,[2,3,15],[3,3,3,3],63410,[266,460,190,190,0,0,0,0,0,0,76,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 15 386 0 0xb2e1500265ecb19400993ad14200263eaa3080098f973f500265e5c9140099392b6200265e40b880098f76ddc00263da7ff00098f3a1dc00264cb4ff00098f896c100265e25444009975c2c800263c7db200098f0bea100264c2f3c400993061ce00263c0e5380098fa804e004c3ea00f00098fa8036004c3e276a000e4f89da5004c3deaab8004cf5c4ae002c3cf7ab800bef0ee02004c3c323a000e4f0c8e500264c3236401313010ce00723ea0784004efa81e080653deaa49018cf5c49080493cf7a4a004ef1f89080493d2ab00002330b49000063c03d4401c8f00f4500063c03ccc0064f0dec10010cc043870044fa2f3000020681ac000081871b0000205848c0001015e9b0000405296c00008124630000404876c00010198e500002066382003a8198dc0002c06635e0004c189d00009e05ea26002c415c298009804f7260020410dad0002806a0108009895c4960055247e2b8017c91f89600552432370009891f8928065247e24902789798204083456c881038890a22040ad5413050006b104c1175b40000205bd80001a656e1c0002825ae500005c157540004e053ef0004d094d340012304e3d0000085315c0001704bb500005c51a940004e244bf00048c11074001230410e21ea380004c57a730016d05e6d80005c9799b0001725aa18001d816a6b00076041542170b8000b05030885c130010a056e30001d095b71000740403720055116d580012415b3b000d525338c0013014c92000150531dc0005414c5c000150531040005414c260013405302c004d010378800be43dce000138406320f6cc0042813cf60001724f36c0005c12dc60007604b6ac001d8102f08017c41f6e0006504024207d4c006a011ecc00074247ac4001d0100dc8015441e96000490479ec00354110230004c043f480005410fb700015043e700005450f8100015043d98004d010f4b001340400e202cb80017c50b13000b904273c00044108a60002624222c001c89074700011141008000ec103e70003b0405e8000ec1015f0003b0622ed0002415b34400e2056cbf0004c54c04400de152fdb005f914bf24016fc479d10004411e6fc0013143d11000a010f36c0065943cc9005be10b73c0001042db4003495000c40b6ac017a040f4b0033d503ce4027104052b0053c1014880002040519009c550120001dd1403940046e005f050105002e704040b0058c10100802e50403f900120100fc001560403de004f4100414003b0400e1001c8100264003b040075001c817981e0126c5a9478073e9014f05b21e01f0256c86c047495b2090039042e5412fc78000a94bf1b00a7252fc0c050411e61b00be2479824003810f31b0073243cc0c050410b64c0021042d9240384908dde009b2419530000e10654900c3a414478006a901c0803cde00ad040f3180174103cc300e65405124018490144300e6040395003d2000e5100f45010a2403d080011500f3f00a74403cf000e4900f39006e5403ccc00f11017d000a3e002a2400df80398907b940ab1007b8c001aa08f004002dc00d3500063005f54000fc033350002701ad465f803023e579802401345a9409064495b20240d144130412fc09084090ca80c03e1428809042950005408dc2419124144090c76903cc24452240510300155010e140e4240438301a89010e040ab2410a4002889004c9003624229242145023a40006390a18d00168c017c4005a1032d100026406d440009101b551225400020448d440007f002350001e4055d40e22222c0005ac500450063c805ac46a500010c056c80000dc90045007008059844bf0001fd04059a010710b64000a5211e60000151406ca0151103cc000d5210b6400214242880000095059480274408dc0004f041e600000810466406540013784067d01ea2014400047210a1080484403cc0021804122200a200093010770803a040144002f904065400360002e890091002e8800bd0004114024401192005210028800430100910026040087001df0405f4004a200281001b0002b4101e0800510010604092200af1000d8006e41029c4001b00253041a250286400063009dcd034540015000144050f1409e4052b10003f000601000d80174c409e4053210002d014281056140009000ad34133d000b3049910001b013841005500b8c40004805490401b5008040585100009028a810eff40ab9005acc78e080001e13d40405f500006c03391000150039240004805a5105bb000f4c0000f00fb0405f50000300073100ad402e8c0238800009009c0416940048200001806e4100ad40431000f4c0460800003025304064400000a00b4913b1416f500b0cc000025714240000500e110023400000805f44054d008a400000100bc900894602c8feb44b45c0⟩
def w15 : NamedWitness := ⟨.typeQ,1,[2,6,6],[3,3,3,3],67236,[180,342,180,180,0,30,0,0,0,0,60,0,0,0,0,0,0,0],unpack 16 401 0 0x127f200015064f780002a0c8b8800054191560000a82c2460001b057a6c000360923180006c121db0000d8313a0000a50570ca000362ae0bc0018015c10c003b4a3ee5000b4147d5e001f2086d68000f150c8ac001e2a19038001e5431ec0003ca863c6000f1589da8005282b892c00c0257050800184ae09b004f895bf9e003b523f12c0027247d508001808fa9b0029411ee8e002a121dc10003c54323b80078a864728007950c8dc000f2a191b2003c55e66a80168680285001155a81e200348b32124006915e663901e06b5347203ded5b38e4072da0109c802d54013b90081abcc10203c0d6a5204018dab64408031b404a910093a80370200b550038040206a9f78000a23403188f552000600403190f51c00060040361001e047a730003d8201088001223cdb0000541799b000300ad6860003c05abc8001110b55e00004216a8600099cad4d6000a20407690002445c4900007820024801da22e1700003c101024008d11704c001260adee8000a29005440054116e300003c0adb880027050048400c9116d580001e0ad9d8003f054ce30004b0a99240005a0531dc000b40a62e0000f094c41000198202f484c26000510a9816001560402d10001843de9000258200e48004e21ee700012c1006641ed98004501008441e7b00001813cdb000240a5d060003c04b71800144096d580028811f8900082923edc001051401090016841f5300093023e3a00028a401090017441ecc0000f02009081eb10003c0202f48006020f4b00003c1009640f3d8002c4510230004b021fa400051043edc000b4087ce0000cc90f810001982035c80f660003f8a1e9600156042f400002aa85da80007950b130001982111600033041008000a2ac464600012d88bb4000b5b116d800393622c9000276b534600078d5b38c0048dab6688001e14048d898118004b153011000f06a5fb600082d4bf2400415a3cdf8004b043d110012c6879b600228d0f32400415a16cc80025d4000e807c98001e3403788020a0009604040b0016aa80331004020012c080605003f9000562807ce000cb500f7800100a01ea8003a5403c30023aa80605006c08017580138040213002f4a8139d0013b002e628020a000e35003cc00342a00708008754009900071a8010e0001f5001d40043ab1163c0004b622c3c00946c45848013ed88b0300361af303c00d9b406cd8d4a3c006f24078d8b643c00a2256c86c003c48178b00089097e3c00b9040125897e3600a7252fc2401056a5f818029ed1e6150005923cc1e0027243cc78004a68798d8018ad0f30900369a1e60600a7b42d90c0063680f92003d2000180807a2802795017a4007a100168100f3f0053ea0025400f3c003c0201e72003fd403cd8009248079980135500d9e0021ea0480800a3e00348201446000dd4021d8000648036f003975014da001bf0043c90036f002bea006d200435400d8c010ba800df801595001b30042ea13694001aa005a1a0034e00085400588001068001f8014557980240259a012cc6a50240c612b64048168256c80500026ad90060078d5b20040125a0500c0234425f812018454bf004028da3cc0280013479803003c68798120146d0f300c0125a1e6008051b4144090042a81e61203735012920004aa021c400095404ca80144480cf1401b090102a8006500af90006c4815f1400d85004ba801b0600255003604016aa00364802d54006c5004ba800d8200b550b94a000c720be8d0018c4009aa1729400020417d1b4e20000b4065f8000168080ed2222c00024028091b001e1001bc46a500009902b64000051240049802708026c225f80008e4100b4400ba10b640003d808f300001441008440126103cc00056a086f600023b5010ba0654000024d013ea05b200006c50012a00453023700019208045301950001b6080bd50028980a20000570405ea80168c007e401e60006c0100e4a014400063c10036a000930058900324401440012d820061400b44005a10036000024080622001a08017a00060040559003e4400a2000648201c0801a8200438004a41000c400901001b0001740800e200140800a20011a04059900370400360009c0202a8801a02000d80053410516a00fc4026d184d5840018c0e5382002d000b75409da800cd00014400630a001f80052340036000b428052300840800168012304002400194a80a450001b002266811d500012002640817750021200148c005a20001200618100021005baa10f9401f8803273000078394e0810850019a000036015f240005400a468000900078d01568002c30078100001e010204000300194a81085000024015e680aa50076900000c019e0406ea800a900052601b9200000c04b608000160071500002800e2a10754057c80000120a14d0192400000a0084500000c0091a00f1001744000004013850092a005a4000001021c4c503218d688510c0⟩
def w16 : NamedWitness := ⟨.typeQ,1,[2,6,7],[3,3,3,3],2385396,[7416,16200,7416,7416,0,1728,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 21 481 0 0x24fe40002ac064f780002ac0645c40002ac0645580002ac05848c0001f8057a6c0001f804918c0001f804876c0001f80627400011dc15ea4a0000fc1570ee0002ac1570dc0004a41570ca001cf81570af000f3015705e001bfc05704300056a14f74a000048147dee0002ac147ddc0004a4147dca001cf8147d5e001bfc047d43000774147c6b0003a8047bff0003a816a01080092426276a0011dc25eaa88001f82402ac085c4a20039f0101680217125800e7c05704d8024fc056fe7800b7604f7a88001f82402ac081f8a20039f0102400207e2580055804091b081f5360013b01799aa0039f0100f2a0039f150086a0039f15a81e1000f78599092002c7095c491800d8095c490801ef095c2e1800d8055c2e0801ef053de9240043851f8924007e091f891800d8091f890800d8091f6e24007e051f6e1800d8051f6e0800d8051f38240151890090031e663901cf8156ce390137a1428e3900e7c5423d39005e854046e900bac5403c390057c54021390057c54013b90042655e608102e20256c88101cf8340368101cf8540290100bd05401b81024365400e01022e055bd80000a6825ae500001dd053ef0001fa40534d0002181049cf000041d1492d000041d144bf00021812441d000218104025b0800bd011eaa4000b1c0402f4087a8e0005220500f4220039f047a730005c881012d821e6d80001b014018308799b00039f056af2000522056ad70000ab056a86000d0b016a6b0008940101a4c2171240013d41570b8002e2014069308017a011704c0010bc056f080002ac156e9c0002ac14041d085b8c0002f4050031e20039f045b710002aa8101a4c200489045b560001170102b74216cec00055815338c0006c01532480011281531dc001128153170000a68153104000a681403cc084c26000c06014c0b000fd2090148820f7a4000b1c0406f1843dce0000f781003cc20021c043db30009fc010122420f3d80001b014f36c0013d424b8c80002ac14b85c0002ac14b71800225004b6ac00225014077d081f8900040b051f6e000b880500774200627041f530008a6011f020000ab050019e107b9c00010e04041d081ecc0002f40501173207ac4000ad1140693081e960005a005010e020040f841e7b0003eb8110230001b0050fd200044a010fb700044a050f9c00029a050f8100029a050f66000fd2050f4b000fd2090b130000ab01088b0000ab01040200043395009d83001ac047998c0039f016a68c00005056a524008aa8d5b38c00e9f055b3440078a055b26c00d1a055b22400a5a854bf6c0145d054bf24020f1813ccfc00064012d9240077e0d1e6fc0038a011e6b400326051e66c008e4051e624004f8050f3b400888810f36c01557850f324020bf850176a5028e300073e3423d30029cd540f93000dda540f4200026d540f3900125a540a2900026d54051900125a5404800006541403f004010500039f010102c002329501008004380500fe40017e9500f0c000679500a440027615008b8002a245008940016c350084c0007e15005e80001a55005c4000c9d5004ec001c2050045c002fd1500414003b0b5003cc0056e9500384007e49500264004ba950021c0025755001f80025b15001d4007e49588b0f003420d6a51e00b3a096a503000270d5b21e008ee095b2150005d094bf1e01bb4094bf1b002af014bf0900b880d04140312fc0c002b8247985402c28240624081e60f00489011e609001ef0d0f31e00576090f31b001ec0d0f30f005460d0f30900baf0d004c8203cc0c03f300428878015ba5423778015ba5414478015ba540f37801fa45405178001565404aa00060c2403de0800f480039f0100f45003499500f420058e0900f3f002dd9500d9e00924150218a50028f8028c824028980057c040288c00efa54021d80097e54021cc00a9e5401b78041e2540147c0058e540ea9140037e00a4d090037500168150036f0056e95003690056e95003660015f09003630092d15001c50018315001c20011715001bf0068595001b90038895001b60037695001b30092d150f08850039f10039f030006a8030cc040012c01314540010800d5c54000a801740540009c02a5455e600900ac234015f0c6a50241228896a500401bc0501182216c80901cf8156c80700360256c801006f014082c8c06810212fc0900208152fc0500010352fc03006c0352fc0102aa8247980700ad4147980500424147980300424143cc0902aa8243cc0500e74343cc03011d4243cc0102aa8142880901959542370902097541440902f13540f3090400554032594025d4200288900e7c14021c90020a5401b090073e540144600039540b88080036240b880500361401cf9500360c01cf9500360401cf95001b2401cf95001b14025b15001b0c00e955001b08008b95001b0401cf950c9f0500add100018e411e50d0004a401531500048402b215000264046815000254006c1500024801b6150002440468150a758500008109630340007d003a8540007900a8c5400019006cc540001500f60540000e003c0540000d00f605403b40897e000038a01019ec2222c00031e01404770c03d50200b3a046a500007e9015b2000097809046dc2012c6044bf0000e26010419020095d042d900007ff010026a207980000ebe040f3f0803d5c103cc0003b7c0432a0001488542d900014885402b50c08dc000c840900ad4300c0188065400008285027cc5003b58c051000027a8901d645004f98c03a262004f50403cc0004da010134d5006a088013d4100a200013680407d05400318301078880168010051000161404002d14014d020036000148814028808012d81002f4000dc80409c60802c701002880014880409090802f1c10021c0014d004056108006c0008ee050110a2005cd04005100043f8102e20200ce704003600053401031a4200e2204001b0003180107a0050190c900018c014880d02c50500051000aa444003f002ac0340a3690000d80136c85000c85004a89000a89301bfc04000b4014c701033105000240004bc1407c01402b923009e1040006c00e340100e2850078f10098b81000120054180408ec94019624004b60c09d5c10000900648c041bb41405c40402ed40c4623c20000783645c0409a81401cf8400006c01dac240005401560340004800e7c24073e1000d80300c3c080000f00708010000c0086415022f850095a0c024d82000024002ac040aad1401cf84004fe08000060037b010239450073e100163830137a080000300cde010000280399150716a50280690049b030000093b28c2405220800001801320501d644002c70800001407e905003505002e38c00000c028809007745007591000000808b80500e64500759100045c300183080000040b8805014b850bd4088a91ac116d3400⟩
def w17 : NamedWitness := ⟨.typeQ,1,[2,6,10],[3,3,3,3],321356,[648,1392,648,648,0,0,0,0,0,0,324,0,0,0,0,0,0,0],unpack 18 511 0 0x1647c0000c01afb60000602c9ef0000d206455800069030ea20000c01860d0001a40bfdc80003005f4c40001812cc9c0000c0563c60000602b0ac8000300584f80001802c24600069015ed10000600af5b000030057a6c000d20295220000c01494d0001a40a17c8000300501c40001802531c0000c0127060000600924c8000300491f8000180248c600069012211000060090fb00003004876c000d20331ca000510598e08000b02cc6e00019c162740000510b139b80045055c328001802ae0bc000c0147dca000600a3eaf00030051f35c00276286d68000a2042d1b000180216770000c010051081549800798108bec0006008459c0003006a0120001802f4e6c0024015c49c002044ae24b0007205704f000ea02b826c00ca815bf9e000d209ed9b00090047e2700081023f12c001c811f53c003a808049881f5360040808770400144243b808008a12191d00051090c8e5002284bccd50012435a9aa800411ab675400208d0a3aa003cc6847b500144340184a00795003cc06a078800510ab85c10051051f6e08028828f9c120060147c74900690a3dce48034850efa200190486e89000a2241fa490036d21471c80f30d08f4e4046e680937000774403c39004c0a0175c80530579820407986b529020123356c88100451a02560003cd500da0402744803702036f24006b106df1adec0000180157540000602a7de00035a0534d0000ea0a90480000c0938f40000e468d4a000030344bf0000ea0220e800075097aa90002e82bd470002b815e9cc002b802f3d80000c0579d1000060080408479b60001440bccd8001a405ad0c000a20ad5e400077416ad70000600b55e00009905aa180024a82d4d6000ba015c490002e8280e2845c2e0000e40802208008a08b82600146015bdd0000d22ade1000030056e9c000180a0216116e3000051020258116dc4000300200c020030c22dab0001e6056cec002160a99c6000a2054c920002e80a63b800174153170000ba0a98820005d014c26000ae00a60580057004006041ef48001440402884000c043dce00028809ed980057004f4b0000180a7a220000c0500810879ec00028813cdb0003482974180014414b8c800018025c2e0000c052dc60005d0096d58002e8047e24000ba123edc000ff051f53000d6808f8e800069147c0800018023dce0000c05010b083d98000288100421000f0107ac4000a20200c020030c20f4b0001e604065420f3d80010204408c00144021fa40005d010fb70002e8087ce000174043e04000ba021ecc0015c010f4b000ae00871e8000ba2400994068a0000858433e40005d1217a000028890bb50002b8485a48000a20400e440028840b130001a4084e78000a204252000096121224000ae0108f70000600846080008a1400e44044580015c041d1c00096020d140002e89066f000174082a3000018241008001680207ce0005d01017a0002e8080af800174062323000a21b1176800228d0053211172000220d88b6c002586c45a4000e41622c90006d9a014441e663000f31ad4d1800e4cd00a220b671800798d4c08c0090c6a6022000db3401d8607a22000b0142df3000049a16ec0000c010b71800288a85b7a0008a342db4000d45a16d5800726d0b68800072685b320017a3428e3001441a11e9801218d065d000246680511402701800301014a30002b82023d50084c601f2600570040f39000c25a051d8004fed0158400099680a560011a340519000c25a0240000fcc5011b80028828098040105000c62080816004e0040144800960401008007140807f20040e0405f42007e00038a0403e7002070200a24000842007bc004ce0403d5001b6020175800a4450084c00012a802f40017414013b001eaa2008b800d101006908008700028810041400a800801e6001740400ea000a20a0070800f301002ac0006008014400174040099001e602003f0005101001d4007980c458a800b13622c3c00241b11612003a8d88b030010268079907981e004e06b528f003b434057082d90f0034b352fc78027c1a97e3600654d4bf09002d668f30a80072343cc6c00211a1e61200060d0b65200060485b2180039341953000289a0a23c004515003928079bc005d0902889000a2680a2f000183405124000c1a02550004549012a2000900807a40043f0403d1402e20201444003d0801680201e7e01260100f3c0039c08079c801565403cd800ab0201e6600768100d9e0028888051100084900147c002c8101da2800e22001b78007882006fc01bd4900375000a44801b7801fe0400da400c62a006c600cf11001bf003fca800d98033c541708a0342100d511800354103081004ee00034e0015cd00162000a86800a3800fe34003cc0034a20019e00438d0003f002586d3880600a2369c40100619a03cc4000e46352812013214040882d90120072340a20625f81202e81437b04000e5a1bd8180216d0ca80c00d2a86540400183432a0100469a03cc502880900db1a11b8481440d02372803cc301440900f79209ae500f309021cda00a25004a4800642201445004a4700300a0252300a20500a228025228028910129100288480948602582404a4200a21202520805109003b90021c4003cc5010e1c00c0a80870c0288140438500510a00ca500258800b28800a22407082806d94006c2402fc481789000c310006c480bc850c36200031c83680d000264017c6861b140002041c8468000f2007c369c400032a020060225f80001140205702222c0001140a01ad30042c40028846a50000bc408045105b200000c0080289001fe1000a2112fc0005400202b820b6400049e023cc00005d010174101e600033601012c2800d23032a00008a02046e202d90000f30a1440000060d00f31811b8000ba0107980000600832a0006b4040288a00fcc8008a080a200010d4100722800ba3008ca400798403cc0010c20801c9400510805100025b0101591001e610051000636020072400276400394400d80002d4080618400bd0004ec080169001680801440017881004520027010021c0030902008a4002b82003600035a040144002a00200a24005f42001b0006b4040060400a684001b000f0c082a0140af22006bd31a3c02000c60604804005a001382a00a25003cc8021604001440098408007e00314340036000a22204d74002e860005a006960402e8a005d0c00f608000d80147010051280009000ca9100ba2802df400b7020001200b52041fa4a010b10056f980003c19bc010297280060400006c02e5120002a00550d000120014488091900081180001e0100810000c0090ca814b94000090060068103940174200000c00ae0101442802764002046004b08000030198c080001601141420c4a05e6900000241658680000a00394400002006da20102500000100b7237bf321504221afe80⟩
def w18 : NamedWitness := ⟨.typeQ,1,[2,6,11],[3,3,3,3],1262,[4,8,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 456 0 0x2c8f80010b5f6c00085ad2e00042d553000215ea9b0008ab865000853de6c00428fc36002147dca0010a168d8008108bec0042d4021001069df480102b893800895c13600408fc4e002247d4d80102191d0008900e001b1e66a8010200d028ea8005a01c003ca80042b85c100851f6e0804280940a38e4046bcc10203340368100aa00dc080d505280035882ed6f6000040b5ca0002253ef0003129a68001894aac00044a412000224bb500010a49680008912fc000c0883a000625eaa40010af51c001057a73000c0bcdb000215e66c0010ad5e4000816a86000c2b53580040571240010ab85c0018501100111704c00282b718001050108b6e200081011002116d580010204116cec001029924000814c7700040a62e000215310400102984c002014c0b001029ef4800224f7380020a7b66001813cf6000429e6d800214b718002025b56001011f89000448fb70006140420fa98006047b300020a3d6200105011002107a58001023cf6001850fd20004287db8002043e70001121f02000810f660010087a580082433e400112176a000850b49000428589800224244800212118200085088b0004483528002041a28001020cde00089046e0004482010006040f9c0011202f400081015f00044bccc600245a9a3000a2b671800915b3440088ad97e001156c9b0020ab644800914c08c0048a5fda002152fdb0012297e4802111e6fc00288f336004447989001221e76800850f36c004087992008142dab001021471800cd0318011023d30008211bc80195065d00042832d60021419590020a0a2480181012807c98008d03d2c002081e7201404052b0050a02910018101464028a8090000414046e0010a0240041400202020580041018802010004100fc00080807bc0041403c3000aa0148800810089400408042600144017a0012200ab00085004ec00228022e00614010e00122008280211003cc0040801d40044400e10050a0055800410028800428013200844007e00222003a8028501a0f303c010d0218d4a3c0209022004316c8780192b64120049031897e3c03094bf1b0048a5f84807352fc0c041a04207985401023cc1e01091e60900648798f002243cc6c00821e61201d10f3030104846ef003541953001120ca92008d01280a23c00490128079bc00c903cc3004a814448022405178011a02892009501443004a809540042404a88020201e90010100f4500a08090009001e84004100f3f0040806cf002440480051f00424028980102014460081008760040804398020408a0036f0062408a001bf0082400dd40082006de01010036900c0801b30020400d8c04120038a0041001bf0080800dc80404006d801020036602150ba81940306000d504b04002dc021a000f600950006f008880025802340010803a20006601cd0002d018a80015002440009c081af3004811101a00621a9409018a05416c809018a054008600c84bf0240e2a5f802043479807008a3cc0180490f302408887980601443cc0102221bd8400490a20240868054021811b848049065410024832a06032406a004c051024104828802022408601e6120e240f302011a07980811502880c04480a212042405103021202881011501440408a806c120154048010800a2240a2809400a000d84808900511804481100310006c480c5003614042801b020214006c9010a003628085001b0404882140e200031c808d000b4404880024a015400121012a0004c814d000254048800126013400091029a135000081069a0003e80950001e802a8000f2013400025009a0000c804d00005404680001c01340000d011b2fc0001010120022222c00030a02300e401446a5000080ad900002440480208038897e0001c103100610b640003023cc000081012006200e2079800090406a065400052404a05b2000624046014808dc00062804801880ca80018102280720062028800020404a008c059005100f300030202500a400c40288000c0809406900510051000302024003600020a012002f40028a0240102005100040404800880308010e00101030800d800081030800a20008101200220102001b0004040840204001b0008082940ca0073000630828a0450068000a2008140a60007e00a140036004a207402c20005a00a040024000aa02302420003600804068038400048010082500c080004803810aa806401c60000f048040ca00d00001b00c48000a806240004800a2034008400007808040aa00006004240aa008c061000012010103a803400001803020550068048800003010080001601440000a012a125024802cc000024bc480000c021406800000a021400003011a0150048008800000804280540220042000001010b69211c22b00⟩
def w19 : NamedWitness := ⟨.typeQ,1,[2,6,14],[3,3,3,3],2228094,[6468,14856,6468,6468,0,1884,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 21 490 0 0x93de0000f00191560000f005664e0000048963c600000489613e0000048961230000f4815eb6000004895e9b0000f481298e00000489270600000489247e0000048124630000f48121f60000048921db0000f48989d0000414057a928000f4857a778002f8855c3b8001e0055c37000238815c32800591055c1c0000eb815c17800795053dd28000f4853db78002f8851f7b8001e0011f770001db851f72800651051f5c00008e8101b6c107d5e0005e8042cee0000121422ce0000121571270007922571258015842404e9085c1420001b015c13c0045301015a821704d8013ec056fe7800f3c247e27000906247e25801584247d50801410247d4f0012c004056a081f536004fb010e3ee0020c49799aa003288d0a3aa001944d003c05004068002ca0403ca800ca206a0788008f415712420055e2570b86003ae1570b820090c14f5f49000f9147e24900558147e2420025e247db86003ae147db820060c147c749012f3247b9c90103e25e663900ca23428e3900ca23423d390065134046e9020a014046e6003ae1403c3900780140213900ca255e60810194435a948100471356c88100d443404a9100ca22403681000122401b8102d7824006b103b58353ef000121e3534d00001ce344bf00001ce3441d00001ce3402388800b2e11ea380008f4040889887a730003bb8579ec0000048979d10000048179b600050889799b000508856af200052c296ad70000f0056abc00002ca56a86000c6d296a6b000831055c2e000a6985011c4200a65045c13000097815bdd000028255bc20000f0095ba70000f009011c4216e300007921403b108007ef116dc40002a30404a10801584116d5800055e04090b485b3b00024e454ce30001d7054c92000418894c77000418854c5c000241854c41000241854c26000e82094c0b000e82050141010f7380008f40405f4043db3000651013d2c000004893d11000004893cf6000508893cdb000508852e320000f0012e170000f0052dc6000831052dab000831011f6e000a698500d44200561041f530006bb811f1d000028291f020000f0091ee70000f00901050207b30000906140414081eb10002418501584200561041e9600009781011a9200561041e7b00018e4110230001d7050064e203f48000a14143edc001062143e70000906143e04000906143d98003a0814062dc80f4b000854410e3d0001d7090d140000ce490b130000f00909480000bee909120001aca9088b0000f005068a0000edc904380000024904020004188903e700015185017a00015185015f0001518188bb4001afad88b240002b8d7998c006c6cd6a68c001920d6a5240025f8d5b38c009c36d5b2b4000216d5b26c000c00d5b224001b6cd4c08c005c9ad4bf6c005f4cd4bf2400a140d1e6fc003204d1e6b400341ad0f4680002acd0f444001fecd0f3fc001830d0f3b4004cced0f36c008544d0f32400a140d0a38c002676d0528c004d52d03e4c004b5ad03ce40085d4d014ac002934d014640085d4d012000041885011b8004ff850105000f0c010102c000810502df61004020011d60403f90009841403f00012780403de001dee1402eb0016021402910009f004022e0003f65402250017f414021300194414017a000c361401710004fe54013b003720140117003c9414010e000edc140105004f8c1400f30042ea1400ea001f980400e100597c1400ab0007805400a2000edc1400990041881400870019c254007e001f98140ae254001d400b7cc188b0900177cd88b030005a0d7981e006f9cd6a51e00aef0d6a503000a8cd01db5316c87801d042401d28c5b2090006d8903b01312fc7801278252fc2401cf8352fc0c021753479854006ba347983c00069343cc7800ca2343cc6c00066343cc3c004e0343cc2401f9b343cc0c02175340f378008313405178001e03404aa0019562404a88008e22405f40800f48006510100f45007bd8900f42008280900f3f007218100d9e002059500a3e007e78900a26004518900a23001818900876004518100873001819500d0b5001b7801d21240147c004ec5400df804de82400dd400b100400dbc021de2400da4025e65400d98011460400d8c02bec04006fc021de54006e400e2854006d80114624006cc02bec041a3414042ea4029988c001aa04bbe8100147001cc0d000b7001ed8d0006f000f80d0004b0036a8d000420094c0d0003f005248d0002d006ef0d0002700d820d79802401d28d01a3d31a94090106225a9401006513401a58c01062216c809011a61400e58c5b200c00b2855b200401944d030de312fc09020c4152fc03008a9352fc01016a1347980300651343cc09016a1343cc0500828343cc0301050343cc01016a134288090081f342370900e70341440901dc73400091403cc2409798d03cc04013f8d014424013f8d014404013f8d010e1c00660900d824047e950365a2002889025e614021c90039c14047588006c24083105005118015189044942000d89020b21400d8500ca21400d8300ca21400aed40036040279c5001b24032885001b14032889001b040328890328850170b900018e426820d000b4404140d0006c4021b0d00048403088d00026407fb8d00024c00bf0d00024407fb8d09f1850000810535e340007d0086c3400079000ba3400025000ba3400015004f0340000e000ba340000d004f034019984a7100004b78101242225f800007020409288888b000078d85010f0b009798801faa11a9400015a8056c800014372410fd480300c112fc00032ac04098a0802b7a10b6400027a2047980001062040df988032ee103cc00038040403288c0ca80001b7810b640008088900ae650046aac08dc0001824900eaf3004188406540001a1010105050032acc02b1a20144000056a04041414016143010d88801062100f3000092a040324140340e20041884028800024a8100af830161b88014221005100016e60403600025f81405eb0400bd00039301013fe200ca20400a200056a01017e2200c900400870004830101e9c1001b00013fe0402580801e8a100144000ab00406f60803aec1000d800120c0409bd080336c10006c000e700418e2940731740251e8c5308e100063033b5804005a0030a854088214010f240005100855c14003f003514340036001d040406df9000e04301fd404000b4014dc0100090007e9d501f02500a4a0c0595210001b0027c6040640940053a40156a840004800add01031fe500675100afb610000900861c0426d61402d664017598c0001e09d848102874500651100001b00b5689000150032a0d00012003289101d04400799880000f00e8201026ee50000300038c3408fe94017be30045788000090083101013b050074110040a42000018022f2040a501401d04401b7c880000300cd50101050500000a0074a441ab994073ec40000090550834000060179a4405e69001cf2200000500ca21400409400000c03288d003ae50090f10017c4200000200a74140414140243c40097988000004032885003d552e761c84aa4e10745b00⟩
def w20 : NamedWitness := ⟨.typeQ,1,[2,6,15],[3,3,3,3],69998,[262,636,262,262,0,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 16 438 0 0x24f78000700c8ab0000e01664e000130ac78c000261584f80004c2b09180017815eb6000130abd360005e04a6380004c293830000985247e000130a48c60005e0487d80004c290ed800178189d00004a8af5250005e15e9de000d82ae1dc001c055c370002f0ab8650013d157082001770ae0e0000d815c17800a582b73300013056e42000960adad4001b853dd28002f0a7b6f0006c047dee000e028fbb80017851f728009e8a3ec1000bb847d700006c08050907d5e001f508f6cc0004c11ed080025823d350006e142cee0004c28459c000985a8042002592b89380083257125801064ae09e003cc1019c42e09b0020811f89c0041923f12c008324041903ea7800700405ad03ea6c009a84043380070aae248401c495c2e180090a004885c2e080388a006681f8924035ca3f1210071247db86002428012207db8200e228069a07ce09010628f8e9200085011ba40c38a0237300121408318f30408055a401b810106a80b0d0006b1020c6a7de0004f894d340005f9225f8000bf2441d00017e4804b21ea38001e6281512004188f4e60003705e7b00004c4bce8800098979b60007992f336000f325abc80014e4b56b8000e016a86000f282d4d6001760570b80038228151a006708b8260006e856f08000704add38000e09015242dc600020c5012c40083116dc400026081052004188b6ac00071040ce10b6760005d15338c000484a6490002ec94c770005d8a98b8000970531040012e4a6130009f054c0b0013e127b9c0013e140089003d043db300083027a580002624f4440004c09e7b0003cc93cdb00079925c640003804b85c00070096e30005d892dab000bb0a3edc001c11402390033841f53000bc823e0400038247b9c00070280a9207b30001062804c207ac4001c02810520041883d2c000710404b90046441e7b0002482204600024243f4800176287db8002ec10f9c0004b821f0200097143d98004f8487a58009f050b130001c1211160003804100800176281f380013c9017a000278202be0004f25a949002562ad9a2002d65009822d97e0020c15b26c011c0ab6448014f052fdb006c82a5f920126452d92400909a3cdf800cf14799b001e62879da0053cd0f36c01b70a1e6900036043cc900932281e96002ec503ce401af8a0295800e2140519006be0809000079c5011b800790a06244010500105020704401008006e8201f8000cc0403de0024c28045c0002950089400190a00bd00032140117004a328021c0037c50041401878a0079802721400ea003320801c200d285002ac00380a0051000df140099005ba28010e005cc5001f800cc8a0c454001d4001c8b1161e0078a5e607802436b528f00aaa95b21e0125d297e3c0510a52fc24038268266312fc0c000448f30a806c891e60f00d8123cc12005f243cc78014e4879878033890f30900e09a1e6060268240f378020c4814448010550145e001c1201e9000df0403d14016e0807a10037c100f3f0021820147c014e240288c004408043b000a5500baa0036f008d090037e016b92006de00f10400da401be0801b1806ac1001bf0089820036c004b04006cc0356a832450106200a84c001aa04b5820028e00a354002dc0338680037804b0d0005700075a00096019c3400108063aa8001980744d0002d01932a00054020b340009c0b0d6bcc01203aad05b6435281201965035e42d9012019650a88425f812014a54bf00c0121a97e00812a14798070024487981204a890f30140091a1e6018024243cc0102544846e12020cd020ca028812020c9058ea01e6120054902880c01292021c3804d2400f280a98800a2240138a00d8480de2419d10006c480481400d8501062801b06009150036040418a00364808324006c501062800d82020c50418a020c4000639041868005a20418d0006c402f9a00090810634000990579680012a03a4d00024c0792a0004882bcd42f1e8000408382340007d006368000f40106d000054020ea000070041d40000d0083a80d7225f800005e08110a222c0003212806f3017690062446a500009602b6400019b24147900b1444bf00012c02095880278216c800067c11e600005d8207508043620798000b741020e406540002ac10b64000d9120040c08dc0014a92003cc06540014b1201fd400d860288000d0c900fea006c30211100418403cc00068020175404c2400c5100a20001560845b200c008028800108040961001b0000831405c88017a000f604079100704400a20008d02047080306200438004b8100984018b1001b0000b6080b8200380800a20010a040b090070440036000970204f8803a02000d8005081043ca03124014f9800318172e04005a0005ea811c50005100a06281e1b0003f0099828006c0142c500c280032304498800168061404082280334c0009000b5820515401fe6063210001b00968080274042608000900377040a7a8009d01630200012021b810a25a01f940226989b2880001e0abf8205bb4020c80000d8086c9009a60000a8045490001200418203cd00052601d8200003c036c0815050000300236481535009518095c800009005d0206c9402688010a2000018027a0815350058a0012cc0b9a400001805d4100002804a2a140f4087a80000120c4cd0000180498a04a5000be400000a029850024a00243000003017828012500a72000001013f140092804a500380400000204fc501c0a349c227138840780⟩
def w21 : NamedWitness := ⟨.typeQ,1,[2,7,7],[3,3,3,3],297666,[1164,2340,1164,1164,0,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 18 434 0 0x24fe4000030327bc0000181917100000c0c8ab0000060627400003002f5250006c055c46c000182ae1dc0025e1570ca0035a0ab8578000a815c178008c408fc360000c147dee001320a0141107dca00123023eaf0004d411f50c0000c28f9ae00006047c6b0001e0a3dff8000d8189da8000c00ae2510025e2571258012c12b829c0009015c1360002409ef4b001b0247e288012c123f12c01aa091f536008c408f81f00030047ba38001802b8923000a895c4908048c2ae170c002a2570b820123123f1248019851f8918005448fc4840123147db8900330a3edc3000a851f6e0802462851c7202465423d3900902a01e1c8091950084e4048cabcc1020918256c88102e8121444080919508de040240a806d0202465401b8101232a007008090d56f600003f04a7de0004921534d0002490a4e78000330124b40001984897e0004922441d00024912046221eaa4000180a003021ea38002310af4e6001c20100ff10f36c0001505012310f33600003056af200000c0b56b80000605aa180024c02d4d60012601024310b8920009485012c10b85c0012005012310024611704c0026102b78400001855ba700000c2808d085b8c0004682809188000308b6e200087010246100036116d580010e02048c20001822d9d80024605338c0002a02992400093014c770004980a62e0001f8053104000fc02984c00249094c0b00124808121883de900001828003083dce00090c29ed980070804009c41e7b00020414f36c00129125c6400001812e1700000c096e300049804b6ac0024c0204bc207e240010e0a0222207db80025b0a01e62003d820fa980057c047c0800003123dce0000181011a103d980008d050135103d620007f8500af900486107a580007c8204802079ec0012f0a204600015010fd2000498087db80024c043e70000fc021f020007e010f66001248487a5800924242c4c00003021116000018904020002a0281f38001505405e8000a80202be00054157998c005342b5292009cc156ce3000510ab6688011b855b2fc003a82ad95a0009e156c9b002230ab64480288054bfb40013c2a5fb6008ae152fc900be50a799f8008f853ccb400210296c920092a1479d1002620a01f41079bf00275023cd68016a011e66c007e828f3120092c143d11000a5021e76801a7010f36c012a0280ef040f3240281c0851c60037e5423d3003932a0cb580057d50528c00276a81f2600285540f390019faa02958002295014640067ea80900000c6140414001b30a0205800a09501008005402807f2001e65403c3000122a01488001b1500894000d8a8020a002cd5400e1001eaaa004c800b355001d4007aaabcc0f0044a25a940c01e112b643c0253895b21b009484ad90a80024256c82404cb12b64060105894bf1b0006c0a5f8480dfe252fc0c08e0127982a0009092d903009a848f30d803342479854026d123cc1e012d891e60900e9448f301802dc243cc3c02f8121e612033b090f3030238008510f0037e542377801562a0ca92001f9503cde000d2a81e63000ea540f30c012aaa0289200205501443004aaa809540015c2403d2001fe1201e8a000f1500f42005404806cf000245402898004b02010ec0025890036f001cea801b4800605400d98004b12006c600da55001bf001cea800dc8006054006d80025aa0036600da5505d028048c4009186000d50092404002e8011f2a0016e0177950006f00a2ca8002b800ce540012c03b52a000660131150002d00ad8a80015007c0540009c07952a02b821a9409035d0ad4a00801789020a10b64048033055b201c00544ad9002005e141f8c425f81202ba152fc0300320a97e008153852d901401f028f300e0404247980501c80a3cc0180a6090f30240a7c287980a0418143cc0301a50a1e600814f890a202407f5a846e12051dd41950301232a0a20481d8f503cc2417e5a805b9401231001444809185008724004ea8036120165540234a0094880036240db02801b0a01235400d810091aa003648048d5001b140246a800d820123543660a01b4900018e41b546800c6a009854002d100072a000948036950004840324a80013203b2540009500af2a000498056950002480440a80012203b2544890a01b4900002041b54680007a000e5400021006d2a0000c80649500005405d8a80001e0098540000e00ad2a0000680bb1503311111600014985058b10096611a9400024902b640001bf0505fe100b5e112fc0004580205e0201314216c80004f404019040f30000184041a68401ce040f30000ddc085b200042354138c4046e0000d21408342032a00067e040a5ca0130880510000498280cd9404e6100594100f300036c02033650084c401440006d804066ca02aa880258080288001b78101861001b0000e885024610017a0008881036c1006d8100288001200207e6200834200438003f0040588400d684006c0005ac080930801860800a2000e701036c10076e1000d8001f80207b6200dbc2000d8003a2042118a0375100018c016c86812d14002a2000288022385000fc01ab82809190000d801fe0280af900a980800168031f8103b62800120009d8502ae28110410001b004ec02050a5002d0804b18400048018fc0817f9400b4201ff81000090075302123c501ba8802b38c0001e0b34048189940001b0091888000a80d5c240db080000900b5e240a68804fb080000f01698081c0940000c00768481c09405b81000012029e81025b280762401a6440000300d14040be0a0163900db3100000603cf0107d42817f140119461f26080000252fc0280000c02e8240020a012490016e100000280918500a12801142000003003f0a03da50000c80000040096240870a000190025810000008072050258285d2421767c2544140⟩
def w22 : NamedWitness := ⟨.typeQ,1,[2,7,10],[3,3,3,3],7910,[32,38,32,32,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 13 701 0 0x21d44000325a3c40003252a44000324b0c40003266370000316635e000d162740000316273700091570ee00031570ca0003147dee0003147dca0003142a9300101422fb001005eaab800c0403085c4ae003415c14e0048900f207e2b800a04323a000725e66a80083404105b3aa0010d0105028ea80103403ca800854041000bca007810086a00395a81e200405a81e1c024599091000c599090800c55c2e1800c55c2e0800c55b8c2400451f6e1800c51f6e0800c51f382400450efa2000490efa1c04090cc0e002a50a38e4080d08f4e404050528e40a6d0126e000c50126dc03d10126cc0385011b9800c5011b8800c501129800c501128800c50204002eb9008140213900644013b90234403f0798204040d01fc16c8810073428881000d419580003541957f0032404ac000524029010195400e010095414d0001ac414cd918c0001896b940002c54fbc0007c54d340007494aac00096548240000a543140000a538f4000345315c0000452ed400074102020b1300003049cf000060492d000131460300013144bf0001f2441d0001d25eaa4000b1402c47a8e0003417a730007856af200018101021aa18000905a9ac000605712400062570b8002315704c0029156e300010156dc40013156d5800161404085b3b0001854ce30001854c920003e54c770003e90072131700002953098003295302c002614f7a400062403483dce00018101410f6cc000504b718000914b6ac0006147e240006247db80023140288011107d4c000e047b300010147ac40013147a5800161479ec001624408c0006143f4800030401880fb70002650f660009850f4b0009850e3d0000890b490001c50b2e0001090b130001c90a5600028909120007890012023dc000a042304000e142298000b2402c8088b0000c507620000c5074700018506a50002c10546000389052b0000490402000b8903e700058903b1000181037b00018501950002c9017a000409015f00040988c680041188b900041188b6c001c588b480034588b24005d17998c0030d01031a9a3000f15a9490003456ce3000f356c9b0003b56c8900033408cc4c08c003c5019413011000d352fdb000994084c4bf24002052da44000b12d9b40002d2d924000e50f44400a050f3b4000c50f36c0024d0f32400a450b718003410b6f4002450b6d0003050b6ac0060d0b688008850b66400ae10105028e30031b4144c08f4c0072508de4004c5065d000305065ac002c106588001410656400061010500bac0528c00a450512400281030500dcc03e4c013e503e0400b1503d08002ad03ce401905028ec00265015840042d014ac009a5014880042504950051900041401500120000385011b80040501170000c501128000c501050007c50102c00801017100402000504062400fe40036100fc00088100f9c009c100f780088500f5400d4500f0c00315012400a4400bac0040100b640024500ad4004c500a4400c85009b40025500924004c50089400c85012500213000a140150005e80010500558003010053400305007501190004ec00445004a4006450045c008d1004380024501750072400414004a1003cc008c5003a8007d10644000e100010400cf001c4400bd00194400a20009440b0400264006810021c005d5001f8007c5001d40194588b030028d00d21e607800805a947801225a940c03b456c878018456c86c0162410d05b209001895b203010494bf1e008914bf1b004c94bf090164902f412fc0c06524f3084020a4b643c00f44b640c02d2479884011a47986c00b04798540142402901e60f0028d1e60900a091e60300481034303cc6c003043cc3c0433409300f309010a901d3007480f303016810b64c004890b649006f50a21e00675008502377801fa42370c003a4034c0655e004890654c009490654900bb5065430025505103004f503cde0038903cc600c6903cc30114902889004c902883007690144c00269006300512401d2405118020240510c03da404a880212404a7c0064404a5800d0403d1403054031000c2003d080090403cfc0362403ce40280403cd800d2403ccc021040367800844041001a20028f80080402898017040288c02054021d801724021cc01b2402940084001b780092401b3c0042401b0c001540147c012540144c00a2408100037e0044900375002090036f00c090036900c0900366005c90404000d8c01024006fc03524006e40272403d4001b600349001b3014150915024d00b730006a81e2040063c03fb40051c038540033c03444002f401b54002dc05b44002ac002d40021c022d4001ec016c4001bc040540614000630074d00057009ed0005100cb10004b012510003f012ed0003300ded0002d012550002a009f100027024b1a710280411a7102403e5a710100405a710080345a7100402c5798024080d01f31a940902e94081000d316c809019156c80300534081002f312fc09038952fc0300fc52fc0102a947980b0021479807007447980500394798030089479801003943cc0b001c43cc09026143cc05003143cc0300b343cc010264437b0a0102437b080132437b040102408140a2024080d020500b6c08dc2400a508dc04034906542800c506541000c506540c00c502050016c0382014409012941440102d2410d4004b0098803cc24056503cc08040903cc040f49028824035502880c03490288040a950144240f5501440c041501440804d50144040f49012928024901292402550014004a480051404100062004a470031404a450131401d401291003490075004a430152404a420032400d00102004a41003140288b00654041001220028890271402885013240288300244028820131405d400a20403c900340021cb003240394008724060900871404c900870804c500c50021c101a2401b0901b5402d400362c02c50234005c800362407c50175002d000361400490095000d830092400d820134405d40084000d81017240354001b2c025101e40006c901824006c502354006c300c240054001b08048902050006c1016240063a007c421900018e4100d0018d001f10018cc00cd0018c802d10018c405b1000b6406cd000b5401ad000b4c0211011c0002d1006b40430000264038d000254034d00024c03b100024801b1010c00009100e340008c005540008b00654000880055400087008d42b74010c000081033340007d003b400045008340003d00fd400026001540002500f4400021018540001901fb400015036540001100ec40000f00eb40000e016c40000d03654041002d929c4000158404d001c2222c000241404cc0102010c46a500001e15b200002b100d40032c0202014044bf00005c10024000cc00a2015042d900000c11e600000c502040074804b103cc000110408d40b6400038900150024c00920237000141401480109019500011840a340033003c8051000072503950038c024200a4403cc0000c1026500608013100a20000604099402aa008e401440008c100550051000d80001c500540004800bd00068501b400ec400a200034101940028803310021c000d0402d001a1001b0000b0401900052001440025140a50003200e84003600034101f40058803110006c000d040c940fac000630055340054059400051003e1408cc01310003f000604003600164410d005610002d00190400f401740030c0006c015450004800df100350153007610000900130400b400021000b1088500f3005d300007867a2407d402ac00006c03a24038c02220000540020408d000f200004801e040df005a200003c01d0409940000c011090355001f000e3019c800009001c1014500f10079200001801d0410d403240014c089200000c02c040054023400000b014140000a004c418d40894008cc193200000922e1404d000001800c5004d0059001420000050131400004004d4031400630028800000c038500fd0081000a20000020031403140234008480000040805007d09508909115000⟩
def w23 : NamedWitness := ⟨.typeQ,1,[2,7,11],[3,3,3,3],1207,[4,6,2,2,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 301 0 0x1477f80057a3a4c0029cefde0013e77c20009f36e78004f9b6880027cb9fa8015e5c91400aed401c004f69ffc002796a070013cb4ff0009f31b80004f98d780047c4e800015e27370012e1dc04008f0c8e80059864728024c3236400a7503c400570b6d00019809000013ec8f8000835f6c00041ad2e00020d5530001064f780008322ac00041875100020c306800105a3c400082952200041494d00020961880010663af0008b31c1000453de6c002286d68001042d1b000c2117d80041a80420020d401b00105712b801023f15c00810c8ee00248646e0012430f2400921843200490bd09002485dac80125e66a80142025028ea8008202d028e39024a02c1e608101d21444080c903280035880f1918c00024c78200010631f00009313e80004175b400060b7b0000115b8700010ad9b0000416b9400044b3420002058ff000092c2e8000495754000a2aa660001254910000929f78001814d34000c09c7a000304ca800008262b800089301800020976a000224a710001024e780004924b4000248d4a00050460300008a2b080004512fc000c2883a000615eaa4000920111ea3800082f4e6001416b4300020ae2480012570b80018ab826001815b5600022ad9d800105338c00102984c000814c0b000409ef4800114f738001127b66001412e83000208fc48001247db80018a3ea6001811e96000228f3d800104408c001021ecc000810f4b0004080280b49000128589800304273c00082111600081074700020c45fe003056cd1001a29808800c50f444006085b9e002842db40028a16d5801810b6640020851c6001d423d30038a07c98002103ce4004080a320020404800010a020a002810102c00c0808040070403f90020201f8001e100f9c0080807bc0080403d50018200c1e607801520121a9478008297e3600c14bf090064a5f81803443cc6c01921e61200410f303006085b2a801042d930010216c9201090a21e004a846ef003d40f30c0042025500049012801e90010100f4500a0807a10060403cfc018201e7800a100f390040806cf000c416a0450001aa0166800a9800c40033c00aa0010e00550003f007ad3880e01269c40301132fc038045798024068b5281208156c80902a202412fc09060a1bd8180a90ca80c03486540201242880900aa11b8481550510240e481d403cc240d480948a011400d8901a20b504c8014c0018e4662800c6a00c44aa019000020416680c8008911600010102900411a9400028203200a225f800090404416c8000b043cc00080204202d900020a01a0052046e00040419500040205a00320288000404084012403cc001508144000b0406200a2001004028004800d800022804800bd0004080c400a20008080438007040140024006c000608028800404044001b000604006c004020750238018c3308003182cc101a800288024500a003300420007e006040036001a2024004600c4000b4024080d40218000d8024101a000090018101a80230000900c820d500c80000f008b40180000d80e2402800480001500a080009003c403800007810040aa00006001c404a0030029802200002406820240000180a020140086010800003034085540b200b30000093d8a00000803100a961207723680⟩
def w24 : NamedWitness := ⟨.typeQ,1,[2,7,14],[3,3,3,3],20118,[64,156,64,64,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 14 511 0 0x49ef0000e16455800070b0e3600018186ca0000c2c35780006059938000312c78c000189613e0000c4b09180014057ad8000312bd360005014a5b0000c0a505000061527bc000302531c00018927060000c4923f0000624918c000a0243ec00018921db000280cc7040012162740001f82f5370002857a92800142bd3bc0006157100000b8a0361170ee000502b86e00076503008b8650002815c1c00027280a845c178007809eedc000a14f74a00100a7b6f000701006883f0000028101b083ef70002811f770005b2818041f728001408fae00023847d5e0033021b5a0001810b3b8000c28459c000615eaab800692f5538001897aa9600784bd39b001805712b801e12b8938009895c49600884801085c14e00400ae09e0015a402c42e09b0040056f0f800512b751c002815b566004849ef570026a4f7a58013127b66c000811f8ae007848fc4e0016247e258022123ea7800161020103ea6c005811f03e001448f747000a047a59801212019b1e66a8010020105028ea80081a01e54008010086a00400d40f1001815eaa4a00c12b8924802095c491801c4ae248400e2570b8600b12b85c1005893de9280304802483de92404028fc492026247e246007123f121003891f6e2402048fb70c016247db8200b123e704807451f1d2400c48080c7998e401c2851c7202034046e90198a02373002050084e402ea8080c79820406a48080c5b220400c4808140a220401c480952202024096a00c90001ac411c6a7de0004a0534d0000d0a25f8000689107400034280a4800688f51c0006010101002511e9cc001f82f3d800018579d10000c2bcdb0003c15e66c001e0ad5e4000c096ad70001c2b5430007e15a9ac002e0a0322170b8001e0a0322006422e0980040056f08000702b74e00038101010b71800098500510032116dc400050202a2008822dab0000e0405c42d9d8004e15338c00080a9924000b894c770005c2a62e0001e153104000f0a0102130980046029816002705007d002690f738000c0200fa001721ed98006904f4b00003127a2200018500b1079ec00098501a1079b60002012e320001c2970b8000e14b718002e0a5b56001705019103edc000f0501c1000e107d4c002f023e040003811ee70001c480c081ecc0002c280c08006083d6200028101510044107a5800070203a2004020f3d8002204408c00080a1fa4000b850fb70005c087ce0001e143e04000f0a1ecc00270501e101e960018050b130001c084458000e141008000f12f33180080d6a52400206ad9c60028156c9b00180a98088000c54bf6c01462a5f9200b334b64900101a3cdf800e851e6b400342879da001a143cdb00470a1e64802b8d08f4c00606829460006540f39003a1a028c801d010120000942808dc00301409c200828007004040200520a01f800138500f78006828078600245402eb00190a0112800b150084c00d0a802f40032140171000c0205a50013b000e02008b80070100438005828020a00ce1400f300542a007500108500384019c080156001c5400a2001602004c8028850021c005c0800fc0042040c8a000ea006a040186009887981e00400b5281802c356c87803912b6436015095b21500044ad904802e256c80c01e0297e1201d014bf03021448f30a8014247983c009123cc12010091e6030028087987803a343cc240570200e203cc0c07e021443c00a1506549000ca81e63000c240f30c016120288600b15012a800544809510012240504007a400400403d140211200e2003d080210201e7e00e8900a260024080511800a54021d800912010e6002890037500484801b780505400da40292a006cc004810036300d44800df805054006e400e2a0036c00481001b300d44879f40672016630006a820b02001fe000d5000b7020ea800378108340018c0171a00096038cd0003f0094680019803954000b403c1a0005401d150002703a6abcc01201735a94090568a040216c8090138a040312fc090818a97e01804054bf0040a028f300e00814068607981201c143cc05004121e601804090f30040a02846e1202054080a028812020340f30905712021c38020900d824002a8284800a22403c280510401e14021c90012a010e100789006c2407a482f0800362407e2801b0a0202400d830102a006c1007890036040404800d9202014006c5010120036180415001b0803c2800d82020240dca033900018e430468005a200554001230062a000908044d0002640b2680012a01434000930121a0004900e0d0002440b2a875d402720000408238d0000f4008a80004200e340001a0022a0000c80a150000540d8a800022034540000f01a1a000070120d0000340d8a80084a7100007c08188888b00008c28088c0301008a11a940002302b640000f85047100a0112fc000460206620110216c800054047980001712094200e820798000a204074a05b20001e14008a0048c0381011b800038501d100ca8001681014280203007c402880006e14060a0080c03c100a4100f3000170201a500dc400f8402880005c08008c05610090100510002e0201c20036000250a0381002f400170203020100200510003e04068401f840087000780808080250800d80007010250800a2000f0101a100801000d8002d0204e2010c2000d8003a0412ca03d900018c02fc68161403020002880448509808001f801e01000d8009c0801540342002c3023420005a00f4040024002b2a06a500f46036840006c0128080e9401c20054100012006e0205a5007080980400024023408451404b2009c300007874792066500006c02d1202c300005403a0204840094400009007c0403c8049880000f01b0081d140000c0108480d8c0b3100001202a010092804c402d840000300e004074a00a1010d100000604501088a810a4017661a088000024d38280000c0322409c800d080000140302802140081801a20000030080a0085009c800000405c24010a00b9003e100000081a05008285ba2277a242780⟩
def w25 : NamedWitness := ⟨.typeQ,1,[2,7,15],[3,3,3,3],1138,[6,10,6,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 372 0 0x89d000082bd4dc00215ea4a0018ab880000455c3b80082ae1b80041570ca0048a7bb7000853dd2800628fc00001147dee0020a3eee0018503083ee5000c15c4ae0064ae24e002257125801123f15c00c91f89600448fc4920124046e9010af304081490a220406a846f0201540368101aa00dc080d500a80340006b1019a9f78001457a8e000a480c80088f4e6000c179b600024bccd800125aa1800202d4d6001010290b85c000c501900311704c0020203216e300010a02216dc40018205216d580010a06216cec0008a9924000814c7700040a62e000205310400102984c002894c0b001409ee70005240641ed9800414f3d80009279b6000492dc60008096d58004040a40fb70003140620fa98007047b30002923d620014502903d2c000851e7b000e487e90002043edc001021f38000890f810004487b3000a143d2c0050208040008103e70004280bd000204057c001131176800456a5240162ad9a2009156cbf0008ab64d802e55b2240162a6022005152fdb0084a97e4807052d9b4007296c9200b9479bf0008a1e88801c10f3b40162879b6010143cc900e0a16d58008103ce4026080a56006140519009820240001c5011b800e28082800b04122008040020403f90020201f8001c100f78010280534002040291002820117000810089400a08021c0020401050082a007980115003a80142801c20161400a200102004c804010021c0080800fc00a04007500b02f303c00896a5030050ad90d805256c8540092b641201495b2030054a5f8d801252fc24051297e0604e93cc15002496c81803247986c03123cc2a02891e60f01248f304806247980c02121e63600210f30f00f487984809a43cc0c09d21443c00d508dde002481e61809240510c04aa01e90008900f4500a0807a10020403cfc02020144600c1008730064801b78060400da40102006c60301001bf00c0800d980c5414a025004980035407c10014700ea80067800d4002f405aa001740275000b7033a8003d80554001c802ea000de04d500063009a8002b80dd400144062a0009605f50003f01ea8001981854000b40e2a0005406b500027064ab528120b256c809031206212fc09080a97e00818900d03cc0381851e60140f28f300607a47980103ca1e60481850f30040c285101206540ca046e120324195030212065014409049207984860900d82406a809405900144481050087240228154006c2402483c8003624082801b0a031400d83018a006c080c9001b24062800d8a0324006c3018a0036080c906280c4000639061a001b08075000b6405a8005a60154002d1046a000d881f50004a401a80024207d4000990aea0004a827500024c13a8001240a54000910aea26500c80001020e340007d012a0001e807500009801a80004a025400021016a0000e803500006409a80002a09540001101ea0000780d500003809a80001a095412444580006141a403446a50000a0ad900009241e403c44bf000140828803885b20001c11e6000040834804081e60003010b6400184846e000d24164032a00020406a02c8051000102815407900a100f300030204500e401440288000c084480688028800181029001b0000c50110041002f4001020720102005100050410402040087000808208006c000628088010800a2001c10590081000d8002020a20142000d80030418a0490081873100063034820950088000a201a143a20007e00b04003600c8a06406220005a018040ea008400090010082f41288000d8048103202310001200b020b500c80d44000240480855405a00e30000783c0208500006c08920002a040902a00b200004803821f200003c078208501c4000060010410a008c0c900001202c104a81d2000018070207d0664000018120424a06100000241e68050000018062815002900000280c5031000001804503e8000010051099000000818503a969219e20c80⟩
def w26 : NamedWitness := ⟨.typeQ,1,[2,10,10],[3,3,3,3],513775302,[1335672,2370456,1001754,1335672,31530,0,0,0,0,119766,333918,0,0,0,0,0,0,0],unpack 28 433 0 0x10c1a000136d70617c800026dae0b0918000742bc15e9b0000c1e182929a000136d70524c800026dae092318000742bc121db0000c1e18331ca0005185e4627400005185e8864200036437a501ab39b2055260032f3ac10801c0052add8b50090005185e46276a0005185e88647400404b0e1023aa9240546f00164cbe107eae00521d48214754006b15a340f9a8017bbdb6807950036c07910086a0019f6fa21df44004898ea439604001d3d64872c06003a7ac90e3d100074f5921c7a1800e9eb24374480040f532868a08003a7ac50d140c0074f58a19f22000e9eb2433e43001d3d62851c7202003b2d0528e406078fda07c9c801070bb403c3902065a48805d72026d06d10084e404da0da2009dc803356444288810166ca16846f0200cd590d00da04067eb72201480815aedcc401b8103771938b70e000010f5cd4fbc000822720a9a6800020043144bf0000400866883a00008010cd7aa900046db212f51c0008db6415e9cc003bf1120bcdb0000e53201799b0001ca6412d50c001004c745a9ac000db2a08ae24800236d9015c2e00046db20a01f9440800fca2022e09800574bd8100099d880028c2f2001461788b7180005185e056dc40014fb50280620f7116d58001979d60ad9d8004b778894ce3000189e102984c0017a95445302c002c44d449ef4800236d9093dce00046db20a7b66001df88904f3d80007299009e6d8000e532112dc600036ca8225b560006d9504400da612000c5b7481f89000207e28a3edc0008db641403d246900060e5841f53000e3a798200133b10005185e40028c2f107b30000a30bc08092823107ac40002ab0a080620f7107a58001979d608f3d8004b778891023000189e1221ecc0016226a143d2c002c44d48872c0001527c050e3d0007e495ca1a28000549f02433e4001f925748058785202f400009b59228051fa3a02ed4001f83cc2808d9a3902d2400032568080657bea02cb80008293208063057202c4c00147c93285610000e07e4109cf0001a2770212fc00069a3c840013f21012900011234a1424b4000ef09128489000618e9a508f70001c2b8821182000bb29a9422980017653508092122a0222c00112782283a3800192f84106a500053f9dca0d1400068c642419bc000d18c8282d90003234ba1059700010e840a0a8c00090b358411b8002406c6480e6acf2010e0000831932820e8002811de904020011e6668207ce0010425c140dec000097232815f000023052902a30000460a42032a000a04779405e8002084b8480af800410970988b6c00063ccda981180028a5e3432c40033d068285b9e000494e2d0b718001a7750a16de8000787cb42db4001abaac685b5600386166d0b688004ceeada16cc8012de723428e30039a24b6847a600bd3240d065d0006420a9a0cb58004cf6b340dca0d18064155040528c013d565020a2d800368b9b412f4ea9807c9804e6d5c140f4b000a84bc681e720065ec68d028ec00593f71a02b080008b6e34052b001d5680680a320065ec68d0120000475d7e2022e00067362440738a388020a0018ffa504040b001acca6880ee447c004020003869a2807f20027554b10007992800be5181003f000315bac0807ce00265033100f78007e2f72201ea800a95d544052adda001758004539c14022500092592880426001e6d391004ec00aa686a2008b80099bf5c4010e00000fbd88020a00475bcd1003cc0024e9a2200750003da254400e1002095c588014400001f7b100264005dc0ce2003f0003da25440075002095c58c4586000dd1c110decc00a74a81216caa000bece342d948004bbe2085b26002a1278d0b649006428d1a16c8c0047adcb42d90c0212a2d68510f00734496d08dde017af511a0ca9800bd0d8341952400ac34d681ba62c301954e0100a23c00921c304144240049bed682881800b6676d04bd3aa6029da35200f378044bb42081e678006b3fad03cc900213cd9a0798601c54b7b40a2240141a56680a2d8016b99cd014490091d7cda0288601c54b7b404aa001215cc88094e000f491b1034a3524007a400347d0c100f450057e6de203dc6a5000f4200054450201e7e00b8251440074c2a005f15e8800f3c002f9ac0201e7200eca8a4403cd8020a69f880799803087971014875280051f0011df0090087300238eda200dbc004dafc44014580011ac38801bf005769bb100375003993f22006e400007dec400dbc023ade68801b480274ec710036600233c362006c6011d6f344007080000fbd8800df803594611001b90029b3ee20036c0046786c4006cc023ade68836a0ce40006a80d09d886800d3803b72d51001620076e5aa20028e00b334044000fc001b3e48b5281202877a914bf0241022b15a1bd820027efd2432a04006b0c42865406003659450a202400f64f9a11b8480b1aa7340cdbb5900a204819b76b141da9f310079848107d66140f3020072963681e60200e52c6d02880c0311aa920288480394b1b405103005e5c0680a20400e52c6d01440401ca58da0252400074f5c404a470128da2880948c015b39b101291403d246a2021c400074f5c4043870128da2880870c015b39b1010e1403d246a201b04815010844116053a00144481e604b1405e9802000d8482a74251400d8907209cc8801b0a0180925100360402239e2200364804473c44006c600335408800d8a020660b1001b0402239e221d164c900018e437f02d9a1eb0fe9000020434bac99a02239e10a7100008d1a88202239e1097e00008d1a8820300691088b00007eaab92030da29001256ee6000b8bf20005c5f88d4a0001cd6b504072250a00061ba8c00b9af64000b8bf112fc00073b918081118d02004505e885b20002f52a8040a30561002fa26440f30001fd84b8205f4f6080b64000c62688a02f4c00c00cc4324006863d1023700016655a0832a000bf040c10439a88401d0ccd1014400020c622080a7f3bb012d09e1008daed8403cc0010ce120205516888017e15220144000b81b5c105449984026830e100510005dff660806c00030c35b100b81f44000ee0b1002f400236550080d7719c00288003d23ba080306f340034204900277818400870011880d82021fc85000b014840036000304e0c100c02fa40106e78100144001844e808090b35c003f28810023ff4c4003600105abf0203fa8788026047e2000d8008311bc104deab8a0b9f40c401f47ac98003182ee90450408384d20002d000812103401e18328046eba100014401f8df20a001f801337eb340036000510188820ad8040002d00187b66680aa7c050049d341802b84e040006c017a954020009000f7e694407785f2804b4711004b24302000120102b2381020645a800010802141f4d04deab8a0b9f40c401f47ac980003c23b7406240555f32804327bd00001b01d82f7920002a01337eb340004800510188824077d400003c011c76c681149e450049d341801b2d0c800009016633c820000c00f7e69440bb468a80709af50004e07240000180fd5dbc100df6f8800001600a30bc500002803ea70a2140d99140b8d910806db8b830000095dd208a280000a01bedf1100000c00f18f1a0000100a61104404ebca28029844100085ce6600137102000001005185e2db587d2228135c98958583780⟩
def w27 : NamedWitness := ⟨.typeQ,1,[2,10,11],[3,3,3,3],2934,[12,12,12,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 11 454 0 0xaa4c006142a3780249799aa003456cea800d100cc0a3aa0060403ca800d10086a003443b10700c90ec40c03243aa4700c90ea90c03243960700c90e580c032438f4700c90e3d0c0325e663900d15b38e4034428e3901850528e4021403c39019100bae40344021390251004ee4034428881018900da040c44029010311006e040c4400e010311001ac40c4646300018954cc0003153ef0002494d3400062460300024912fc000f2441d0001897a730006440621704c001815b8c0006456dc4001855b560006456cec001914c26000c05302c003013db30006447d4c003011ecc0006447ac4001891e9600060479ec001910f66000c143d2c003010ac20003242a9c00069091200092423dc0024500c808c10006142298002490188088b0003141d1c001e9006806c00006041a94001e9068a0007a419bc001e905b2000624165c00121054600030414ac000c9046e000614114c001250402000f1406200f9c0024101b0000604065400181017a000c14057c003057998c00645a9a3001915b38c006456c9b001914c08c006452fdb000d14bf2400944799b000d10f3240094432c4006050caec00c142db4003050b6ac018142d990040508f4c0121423790050d0668400214197400505065ac01a1419620020d0656401214144900381004c03e4c00d140f810008503d2c004140f420020503ce4034140a3b00305028a40040405610028d014d000414052b008850148801004213005190044101170006440414000d10102c003440402000d100fe4004c403f00025100f9c0064403de0019100f540094403c30025100c180034402eb0019100ad40034402a3000d100a4400c44026d000710092400344022e000710089400ac40213003d1007080034401b9001910069c00344017a00191005c4004c40156002510053400944013b00251004a4003440117000d10041400c4400f300251003a80064400e100551003180034400bd0019100288003440099003710021c00644007e00251001d40154622c0c00d16a51e003452fc7801914bf03006443cc0c01910decc004242d93c00890b64c00a242d92404890b646014242d90c0609024c08dde0032423718008d08dc300e2419530040906549012241951803890654300c241447807090510300e240f3780c0903cdb00c240f318008903cc3026240a22403090145e008240516c03890144901a2405118040d06cc0144300b2403d2000d100f450064403d0800d100f3f0064403cf000d100f390064403cd8019100f330064403678049100bd600344028f806d100a2f00344028a400d100a2300644021fc00d1008730064401b780551006c60034403400148801890051f00644014580251005130064400df808510037b0034400dd401910036f00c4400da40251003660064400d8c03d1001ce003440072c00d1001bf00c44006e400d1001b600644006cc03d106141150078c001aa0300400654011100159002440054c00910014d008440052801110014700e44002dc02910008a00444001ec00910006f00a440018c00910004b00a440010802910003f00a44000cc02910002d00844000a800910002701845e600902516a50240f456c80903d14bf02418447980300d10dec20042432a0800890ca810042432a0300850a20240634063023709018907980c041419504018906540c0a240e201440903050510040c2412200f309048503cc0806140f301048902882406240a20302090288040a2405109048901440c0a1405102020d00cc0144040f2404a4700d101290c03440438700d1010e0c062403609019100a22412440288200d100a2040344021c900d10087080344021c100d10190006c240624014460189005108034400d8a00d1003624154400d8500d100360c034400d8200d10036040644006ca00d1001b240644006c500d1001b080344006c1019106140f100018e412340063301910016900244005a301910016840244002d90191000b44044400125009100048c0244001210091000268024400099029100025406440009301910002440a442a40000810c0d0001e8024400079019100011402440003d011100006c0244000190091000054084400011009100003c04440000d02110190030897e000060622c0003d1025003086a500006140c400c200c112fc0001810250018801842d90000604124006203cc00030503080b64000c14237000489020800840654000804122010101440000810788060403cc0006040c2014100a200010107080604014400080403600019100d000bd0006140f40028800181037000c80087000614034001b00030900d0018800510006140c400620061000d80018103100308001b000614245042401e31831000630408100168012441840005100305030c000fc01214003600411081000cc0184000b400c04065002400c301810001b0030106100004800614224006301e10000900181031410900f0c0001e0e40418400006c0309030c0001500624000480111061001880000f006040c3018200002401810000600c441a4012200000c030100002c044408400000a01890a94079000002418340000601110000140a4406300000301890194021000000806140a400c20000010305ef487c841f80⟩
def w28 : NamedWitness := ⟨.typeQ,1,[2,10,14],[3,3,3,3],34608,[96,216,96,96,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0],unpack 15 489 0 0x85f20000c05848c0003015e9b0000c0524c800030124630000c04876c0003015c37000301570ca0003055c1c0000c05705e0012015b908000c156dd60003011f7700030147dca0003051f5c0000c047d5e0012011ed08000c147ad60003010c8400018142a93000c055c496003025704d800c091f8960030247d4d800c09018080a8de003005e66a80060d0a3aa0018340184003ca8009010086a003045eaa42003095c490803024f7a49003093de90800c247e249006091f8908030243be88009090e581000c2439603003050e3d1000c1438f43003050d141000c1434503003050cf91000c1433e43003057998e40303432c4900b4d0a38e40303423d390060d0528e400934049b80030500f0e403c1402139018050a220406034237810120d0512040273401b8100911001ac40cc35ea38000f09021087a73000240403021e6d8000301799b0003c25abc80009016a860009005a9ac0015015c2e0003c240602001811704c0018015b8c0006024030216dc4000c0100f0800c045b5600030056cec0027094c92000180531dc0006014c5c000181531040006094c26000b425302c002d013dce0003c1403c10f6cc001b0100c083cf60000c04f36c000f092dc60005404b6ac0015051f6e0003c1403020030107d4c001e011ecc00060247ac400180900f0800c041e96000300406c2079ec000c010fd200018043edc0006010f9c00018243e040006090f66000b4043d2c002d010e58000301438f40015050d14000302433e40015090bd000030142ed40015090b2e00024042c4c000c090948000241424b400060909120006c2423dc00060908a60002424222c000c0906c000030141a94000f09068a000480419bc000f01046e000302410e0000909041d000182400620100800258103e700048140654000605017a0004804057c001209006107998c006635a9a3000f0d5b38c006035302300168d4bf6c0036352fc9000c0d0f36c0018343cc9000c0d0cb100039342dab00018d0b66400093428e300138d08f4c003634197400078d0138c0528c00a214145b00054d0512400423406c300f93000d8103d74001b340f4b0003cd03d080009340f39002d0d028ec004534053d000d8d014d0001b34052b00204d01488004b340519002d0d01200007814046e000f010105000fc04040b00090501e040100800780403f900180500fc000841403de001b0100a44003c140225000f050084c00c01401dd00090500904005e8000c040171001b0100558001814014d00121100fd001444004ec0024040117004b05004380054440105005705003cc012c0400ea002701039d00038400b10400ab001805002880054440099005705031f00021c001c84007e002701001d401981622c240018d7981e004835a94780150d5b21e0048352fc780270d4bf030012343cc0c0048d0b64c0036342d92400d8d0b6460018342d90c009cd0a21e009c342377803a8d0654c002d34195240024d02d0c034880511e003604144240030d051030039340c0300f3780690903cc90006340f30c02acd02889005434051780054d0144f001b340513000a8d01449008a340511800f0d0144300ab3409c2003d200090100f45003c040844003d0800c0900f3f00240403cf00240900f3600842403ccc0030100a3e00d8240288c006010087300182401b7801509006d20030240148801d090051f00142401458011090037e012c2400dd402d0101b1000372000c2400dbc039110036900680400d9801e0903250003630033040071400f01001c2007824006fc03909001b9002404006d801e1103e50001b3000324060500c04034830006a80f3010014d0024340051c0130d00075000834001bc0180d0003f000834000b400a0d0002700803403041a94090060d5b2024030352fc090210d0ca820012142880900f0d08dc2407834195040030d06540c01834024300ba20144090180505100403034060300a2200f30901e0503cc08012340f3010120d02880c024340a20100a8d014424048340510300a8d01440801834051010120d010e2c024140438800309010e1c078240438500311010e0c018240360900911009100330800a22403c14028850031100a20401814021c5003090087040182403c2001b090180500511802414060400c02000d890180500361c0302400d86003110036140542400d830090900360800c2400d8101809001b2406014006c700c05001b1800c14006c501511001b0800c44006c10181103014057100018e426434001b10030d00048c01834001210070d00026407834000950090d00024c044340009101e0d0961000020413834000790040d0000f401434000150080d000034020369c40000f0597e0000cc240244222c0002a090121000f0c033086a5000018156c800006110061004b0802a044bf000048040842007810b640002a011e600001844018400c0200a8103cc0002d0101e080b6400054140303003c200181023700012010060c01808001840654000660400c300ae200a8101440000a8100c0c03a880360403cc00072040c620084100a200013810030c04208034840144000a20403c400360001209009080030400bd000540403c4007820030100288001801009100270800c04008700054040782000c1001b0000c0102108005100030040304009c2003c1000d8001b0102d0801504001b0006c0418c5021c40006300690d0061400168006c4409c50036400051009305000fc00cc340036000d9102b9006904000b4012004002400450502a140120c090040006c010804018500604018c100012001b0101b14039100ab040002401a404168503fc40144313b0200007824f0100f1402a100001b00fc240005401e0d000120036440d2400cc200003c02d0100c140110c02d080000900840409040000180060100c1404210030080000300f004042400000a01b0905d14075100480c000024d44240000600a910169000001403c2402430000030090501390018080000080241405a400e42000001009052df08a170450100⟩
def w29 : NamedWitness := ⟨.typeQ,1,[2,10,15],[3,3,3,3],506,[2,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 388 0 0x5c37000455c32800455c1c000415c17800815b90800451f77000451f72800451f5c000411f57800811ed0800410c84000455c49600491f89600491f89240490130288810224237810224036810144006b102353ef00022534d0002244bf00020441d000225ea38001140887a730004179b600049799b000496a86000816a6b000895c2e000490221704c002056e30002256dc4002240885b560004502216cec0011532480011531dc00105317000105310400105309800405302c00404f738001140483db3000813cf6000493cdb000492dc6000812dab000811f6e0004501207d4c003047b30002240481eb10004102207a58001140881e7b000450fd2000450fb7000410f9c000490f81000410f66001090f4b001090b2e000490b130004509120004508f70004908a600045088b00049068a00041066f0004904020008903e700089017a00089015f000814bf6c00854bf24018d0f36c00810f32401810cb1000450b6ac004508de40045065d00045065ac004505124004103d2c00c503d0800c500900f39008840a3b00204052b00514052200304051900804050012000085011b80091011700041010500141041004020010403f90010403f00030403de00214029100104022500104017a00214017100204015600114014d00144011700414010e0021401050061400f30051400ea0030400e10071400ab0011400a200244009900614008700314007e00344024001d401a16a51e00894bf1e00c94bf0300490f30300490b64c006d0b64900890b64600690b64300690a21e004d08dde01090654c004906549002901301447804a41440c01240f3780a240f31800b40f30c06240a22403240513c01240512404b40511802240510c062405000f480089024003d08010403cf0022403cd80204036780244028f806240288c0144021cc012401b78032401b48012401488022401458010400df8074400dd4018400dc8022400dbc042400da4010400d98022400d8c0524007080224006fc0424006d80224006cc052411404401cc001aa03810015300510014d00710014a002d00147014d000bd0071000b7016d0007b00b10006f01cd0004b00f100042012d0003f007100033014d0002d01110002a002d0002702cd97e00c0490341a940901256c80902252fc09072432a04009428809023408c08dc2404906541004906540c06904a014409021414401023404c03cc2420903cc0804903cc040c902880c0650288040890144240c901440c0690144080490144040c9010e1c089010e0c0450240028890324028820144021c2014401b0902241100036240c9003614051003608049003604051001b24045001b14049001b08049001b0404904501100018e410d00168c051000b4404d0006c404d00049402d00048c02d00048407100026413100025409100024c08d00024807102400009102b42d00002041cd0001e40510000f405100006c03100006403100005406d00003c03100003407101425f8000424050012222c00031405004200846a50000815b2000049014014803112fc0003040c80310b6400030479800011405004201040f30000c10b640010908dc0014901200240654000e104200a4051000061062010403cc000c103200a40288000a105200e4014400121014003600022404800bd0008101400c801100288002040500320044008700081032001b00010408800510008101400c8011000d8003040500320084001b00081045019005311c40018c0a8100168008102500500014402c50330204000fc004104400036001040d00b10002d00b041840009000c1014008c0d10001b009040d007100012009041101410000900d041140e400007808341100001b014901b00005404240004801440f007200003c020404c072000024020400018034413007200000c040405401400000a01241d4094014c000024a0500001804501c000005011404800000c04501c00000202140700320000010216a4827110c0⟩
def w30 : NamedWitness := ⟨.typeQ,1,[2,11,11],[3,3,3,3],2526,[12,12,12,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 11 443 0 0x2a37800c90ec40c03243aa4300c90e580c032438f4300c90d800c03143594300c50d140c031433e4300c57998e40645a9a3900715b38e404c53023900710a38e40b1403c39019100f0dc03440357700d100bae404c40213901910084dc034401a7700d1004ee40345e608101916a520401c56c88101314bf20401c4288810149051204022403681019100d9fc034402fbf00d100a404034401b810191006dfc0344014bf00d10038040344006b10211918c0003153ef0002494d3400062460300018512fc000f2441d0001897a73000605704c003015b8c0006456dc4001855b560006256cec001854c26000c45302c003013db30006447d4c003011ecc0006447ac4001911e9600061479ec001810f66000c043d2c00311091200062423dc0018908c100061422980018500c8088b0003141d1c0018106c00006141a9400185068a00060419bc0018105b2000624165c00185054600061414ac00189046e000304114c000c104380003141008003c5018403e700090406c000189019500061405e800301015f000c05e663001916a68c006456ce3001915b344003456c9b001914c08c006453011000d14bf6c003452fc9002511e66c003443cc9002510b6d000e142dab006050b688010142d990030508f4c01214238b0008508e08012142379004850668400614197400585065ac01a141962006050656400e1414490028103e4c012140f810030503d74006140f4b0038503d0801e140f3900d85028ec00c04056100381014d000604052b008850148802004051900b850105000344040b00191010080064403f90019100fc00034403e70019100f780064403d50019100f0c0094402eb0025100ad40034402910019100924003440225001910084c0094401e6000d10070800344017a000d10055800344013b00251004a4003440117000d10043800344010500311003cc0034400ea001910038400f4400bd000d100288003440099003110021c00344007e00191001d400f45e607801916a51e006456c87801915b209006452fc7801914bf09003452fc0c02511e609003443cc0c02510b64c014242d92407890b6430160423778030908dc900a242370c07890655b002241953006890654901e24195180189065430162414478010905103014040f378060903cdb00c240f33c018903cc9016240f318030903cc3042240a224038102883006040516c03010144c00c24051240a0901446010240510c0e090129c0062403d2000d100f450064403d0800d100f3f0064403cf0019100f390064403cd8019100f330094403678025100a3e00644028bc00d100a2300944021fc00d1008730094401b780311006c60034401b0c00d100516003440144c00d10037e0094400dec00d1003750034400dbc0311003690034400d98019100363012440072c00d1001bf00c44006e400d1001b600644006cc049103140c10030c001aa0240400684009100195004440051c03910011a002440036c0091000bd00244002dc05110008a00444001ec00910006f00e440012c03910003f00c44000cc04910002d00c44000a803110002702645e600902516a50240f456c80903d14bf02418452fc0101911e600c03443cc0901910f300c03443cc01019108dc2406141e6030109065410062419503028901880510240e14144010309030803cc2412140f302018503cc0412240a209018902880c0a240a20103050144241224051030289014408062405101048901291c062404a4300d1010e1c06140438300d100d82407c412400288900c900a20803440288100d10087240344021c200d1008704034401b0902b100362416c400d8500d1003608034400d810191001b240644006c500d1001b080344006c1019106d40f900018e4123403500063800d10018dc04440063401110018cc0a4400631011100168c0444002d90111000b440444001230091000484024400099029100025404440009301910002440a4400087009106d40e10000204123403500008000d10001fc04440007c01110001ec0a4400079009100011404440003d01110000840244000190091000054084400011009100003c02440000d021188b0000f4406400c21a940003050310030803044bf0000604094006200610b640001810490018801840f300006040e202d9000285040808dc000814062004101950002010488058405100002041c2020100f300018106880204028800020416201e1005100020100d8000644062002f4001850310018800a20006040c400620021c001850190006c0006140340062001440018503100188018400360006040c400620006c0030509141090078c0018c0ed0406500051006910090018c000fc01e1400360041108900304000b400604065008401e10001b003010004801a442440241000090018109141090078c3f080001e0db040006c07110110018c0001501824000480411089003080000f0060406500a401e200002401810610000060060426401e200000c018100002c0c240000a03050a9406100000241b340000601110000140a44062000003030501940000080a4406500a400c20000010185019081c8bc4415c0⟩
def w31 : NamedWitness := ⟨.typeQ,1,[2,11,14],[3,3,3,3],588,[2,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 425 0 0x263820010661660011570dc00105705e001047ddc001147d5e00104321000106a012001257125801247e2b801247e2580124030799aa002d0a3aa0041014003ca80105712420124f7a4a01247e24901247e2420125e6639013428e390134021390115e608101456c88101242888101a403681014409402c0006b104353ef00021534d0002144bf00021441d000215ea38001240447a730008179b600049799b000496a86000856a6b000855c2e0004901200445c13000815b8c0008901116dc40010404801116d58001040885b3b000414c92000414c77000414c5c000494c41000414c26001014c0b001013dce000410110f6cc00204f3d800124f36c00114b71800204b6ac002147db8001140481f53000c11ecc000891eb10008901200441e96000411e7b000c90fd2000410fb7000410f9c000450f81000450f66001090f4b001090e3d000290bb5000210b2e000490b130004909120008508f70004508a600049088b0004906a500025068a00041066f00045046e000210402000a903e700061017a000610120057c00085e663002356ce3002353023001352fdb003352fc9004343cdb003143cc9004142db4000942dab000b42d990011428e3000b423d3001341974001b4196b000940240528c008105124004500b00f930011416c03ce40025028ec00a5014ac00ed01488004501464018d0120000c5011b800810105001410102c0041014008401008008100fe4004100fc0004100f78008500f0c005100bac004100a44006100894006100c00240084c004100c0017a00094017100144014d000c4013b00314011700514010e0020401050060400f30051400ea0030400e10079400ab0021400a200204009900604008700414007e003040d0001d401217981e00515b21e004d5b20900494bf0300c10f30300c10decc002d0b64c00a90b64900e90a21e006d08dde00cd0654c004906549004903cde008903cc9002903cc6008d03cc301c10288900810144901010144600810144301c1014003d20020403d14008409000f42004900f3c010900f36008900a2f004100a2300410087f004100873008100c001b7801a401b48012401488022401458010400dd402a400dc8024400dbc052400da4014400d98022400d8c05440071400c4007080244006fc0424006d80224006cc05241940b4038c001aa0781000ff006d000cf0031000bd00f1000b7019100075004d0006f01d10004b00310003f00ed00033012d0002d01d10002a00ed00027035103c1a940900a40905b202404d01301084bf0240850ca8200250a202408d02302370901941e60300a402c065410045012019503011408805102412505100406505200f30904140f30201140f301029402c02880c0250288040450144240a501440c0650144080650144040a5024008800a22404500a208049008708049014001b090124110012000d89021400d85012400d82012400d810144006c90124006c50124006c20144006c101140d40640006390b34002d100b4001b102440012301c40012102340009903b40009301c40009201440009103b41540dc00008102340007b00c40004500b40003d01340001d00b40001900c40001502c40001101c40000f01340000e01440000d02c69c400020405088b00010901400c80311a940002056c800010405005200c44bf0000c105200442d90000c11e6000049014018802103cc0003042d900041402c02a006408dc0002100a00640654000c103200e405100006100b010805900f30003040a802900a2000304128049005100040405000d80008900c008800bd0002501400c8011002880020405003200440087000810120084006c00041032001440010405003200440036000c100c00e80210006c0020415407c000630093405402c0005100b140cc0310003f003040036001440f00810002d0060400240051404c1010001b006040b003100012006040f01010000900a041540cc00cc6c20000782d0405404400006c022408c04200005402040004804c40f001302080000f01810000c0049015004c07200002405040f001200001806040f00e200000c07040000a00c41d4094014c000024c8900001803100001409100000c08901400000203240700320000010214a88c511340⟩
def w32 : NamedWitness := ⟨.typeQ,1,[2,11,15],[3,3,3,3],903839,[4260,5946,1554,2492,0,0,0,0,0,0,1768,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 19 316 0 0x25827000dd1395eec003745da310000dd0f2c040003743ecc5b0001ad3b2fbc0006b4c029e5acb854003593b2e090006b5c006b5acb19400c253b2c590006b5ecaab0001ad3b28fc0006b4eb453800dd0fad142003743eaa33800dd0faa8c2003743e5cfd400dd1797245003744e4adb800dd0f92b62003743e40bb800dd0f902e2003743c030949db770001acf76dd90006b4da7ff000dd0f67ae50006b4d61f94001ad300c2523a1dc0006b3ce8764001ad32d3fc003743cabb94001ad31bbe50006b4e25b0400dd1789511003745d70b2000dd0f1f6c8003743ea013800dd0fa8048000255ea010800dd0fa803c003743ea00d801ba0f017a5689da5000ff3c2d2b8005faf0bd00002d34c2ed4000b4d301200000ea3c03d0800148f85f20001e10524c8000784198e08006a206635e0014e010c8ac0020a14321000305010c7b000414043b838008281013790010da000a0043303301c7450a220414182403681021491021494001ac40b263682f00002b499e340000ad264630000adc18f040002b70631f0000c88189f400032215d6d000267c56f6000028e05b870001f5c96cd800028e15ae50001f5c5668400062b258ff000108496174000421255d5000421c154cc0002b7254910000adc54fbc0016e82534d0005ba0138f400099f24ca80000a381315c0007d714c060000a3812ed40007d724a7100018ac9273c0004210492d000108491a94001087046030000adc915840002b7144bf0005ba0110740016e815ea38000d2c90064c80009447a73000ecf0570b8000d2c90130485c13000ecf05338c0005a414c2600004105302c00010413dce00034b2402fd20f6cc00362811f6e00034b2404c1207d4c003b3c11023000169043d9800010410f4b000041042f4000035c50bb50000d7242cb8000d2c90214880b130001e104273c001c44508a600004224064820222c000388107470005b404180c00035810402000556040f9c0015581037b0000d62405e80015581015f00055605301100035850b73c016dc042db400409c5036c040b6ac01214042d99006fa4508f04001c5140f8100355c503d2c01062040f3900a78010158400d5704052b004188101464029e0040480002b3050105002b2004040b004c30101008024fd0403f9004370100fc001aa10403e7001e60100f78011790403d50009e015b21b00292242d9540123010b64c0189b242d9240884490b643006712423778049d4903cde00ca0040f36c02c78903ccf00239240f32404abc103cc301468040a2240200810145b00b1e040512404abc101443014680403d4400280101379001cd8800f4800ecf0403d140400c101f6d003a38800f42001120403cfc020e0100f3c015c32403ce4020e0100821000f36014ad2403ccc00c60100d9e0017ec40d30501a60401dd430006a816e0810014d00c28440051c00f3b1000cf00380c4000fc017d516a50240315452fc0901f9490dec0c071d2432a0301c74508dc241250241440907030502450803cc242c6514025c200288901afc50204100036240ecf141f73501f3d40006390ae90d0a84542179100002041cd534062d2222c0004d7050468c80566c46a50000828041c0020159b112fc0001b98102e4042d900023d60400f4201484103cc0008c24104aac80b64001072142880000108504940808dc000f11041e6000010810654002161040c3b2014af101440003c4410531c805c50403cc00253f040a2000bfec1055e080144003ba20403094003600020a4900575000aac400bd00072a04081020020a100288003c44100bc08008700163b0404082001b0003020100510010100406121000d8005fdc1001b001e09041517501e9d4025e4312d8b10006304f3381003594001440563314026840163f30100110003f0095301000d8007d24400a3400dea30166a10002d0173fc10371d400935000090014b41404c6501342302cd810001b0154a8100935000048054b8040ddd301c2f1000090288ec10775141043500001e01fffb40292500006c0c568900b710048dcc0258480001500dab040004801ec5100b71003df4c02f8080000f04023040c255005c330000240dc2010200900000601953040358500f7d300768200000c183c01133a1412f7100c5c0c000025b39e14000010240c9e4a448424424af4dc0⟩
def w33 : NamedWitness := ⟨.typeQ,1,[2,14,14],[3,3,3,3],8195370,[26424,61152,26424,26424,0,6486,0,0,0,1380,0,0,0,0,0,0,0,0,0,0],unpack 22 445 0 0xc246000444c15e9b000222609231800111304876c00088982f52e000036c55c3700037ce2ae1940059b2157070001fe78209ddd11705e00062a027bae000036c51f770004f9828fb940059b2147d700025da0209ddd107d5e00062a02f552c0076f897a7360016b04ae251000d8625712700261612b892c0166c895c13c001eba080c24c85c13600ce7009ef4b001dbe24f6cd8005ac123f14400361891f89c00808e48fc4b0059b2247d4f0001bc0203093207d4d80339c02020340281c417aa908067384bd47040339c15712420029712b85c10014b853de9080673849ee7040339c147e24200297123edc10014b850e5810005642872c06002b21438f44001590a1c7a1800ac850d1410005642868a06002b21433e44001591219f21800ac857998e4067386851c720339c3423d3900ce71a0237480078c500f0e405e262bcc1020339c3428881019ce1a11bc0806738d00da0413eba48037020e4b1240c16e23d39800673805e7b000006d92f3a2000036c900edf08f36c000ce701799b000a2b42b5790004b1b05ab5c00041102d50c0030a2c56a6b000ff2408166c880261608b82600156b415bc20001b0c2add38000d8614037ce42dc60004c2c140b36440024cc45b710000a5c08166c8802cd908b6ac00014b8105b0b08b67600009f014ce30002d482a6490003bbe0531dc001ddf0298b800089a054c4100044d0280125444c26001c46a0a605800e6ca140c16e41ed9800673804f4b000006d927a22000036c500edf0879ec000ce7013cdb000a2b449719000082214b85c000411025b8c001fe4852dab000ff2408166c88023a6083ea60016a3411f020001b0c28f738000d861404f9840f660004047140504940f588003fee940b36440166c841e960000a5c08166c8802cd9083cf600014b8110230002d48287e90003bbe043edc001ddf021f3800089a050f8100044d0287b3000e6ca143d2c0073650a1cb00004f6850e3d00022682868a00013da2433e400089a1216260002b50509480009b8b284890004dc594222c00056a120804000ce70903e7000348c480bd0001a4624057c000d2302f331801bb9ad6a68c0042ed6ad9c6008f10353023002fbc9a97ed8014b50d4bf2400e2356879b6004d53b43cc900388d5a14718015462d08f4c0040476832e800055e34042f9602946009d9b040f93003b4a9a079c801b7ecd014ac006534680a32006dfb3404800016308a126291004140017018202058008b2c501008027f9a2807f2004f430403f00048a48a01ef0023a38500bac005b542805220040861402250020d70a0109802319c5005e800b76e0802e20032351401560004490a07a7c10013b00114402008b804743050043800f88c28020a0150a81400f3008e860a0075002741050038403225c2801560054981400a20047450a004c8053e0050021c0149d02800fc00af4814007500c8970af303c01bb9ad6a51e0042ed6ad90f007131356c8240002c5a97e3c012dbcd4bf0900a6596a5f8180711ab43cc24026d61a1e60601c46ad0a21e00aa316846ef002023b4042f960288f008ee0040f37803b4a9a0798601bbe2d01449006825680a21806e71b4186e04007a400645b0403d1401165920dd142003d0802b908201e7e018abc900f3c010b624819e90800f360074ac08051f004e73240288c03f3092010e60110609006de017190480291003ed9040147c01a2d9200a2c002ae09005130009204801bf00dcd12400dd408e8612006e401c2b890036f02a1504801b4811d0c0400d980583812006c6073c241001c500f93a4800e100aaf724006fc0c57882003720378cc9001b601d5724800d981cf09240ce70a019ce1011169180035406f5401001470161d668005b808de634001bc074849a0009601b06cd0003f00cf7a6800198044b834000b404fed9a00054008bb4d000270311c8680ce70c6a502404362480e1f0c5b202401f2c2827984c4bf024066b428f3006021c3343cc03005e51a14404808da8d08dc2407a706832a0801875340e970602881200300240f30904c111a0c3a82002889035520a01442800910500a20804604480439200b6224021c5001220a010e1008c085006c240e8ce280288c01d45241cef24001b12099b71400d87018648a006c3000ac850098210006c280a100500360c072002801b04025b41400d8101c80120036480e4005001b1c061922800d8c002b214006c501da20a003618009945001b0804b684800d82039002419ce0a05e5f100018e45102468005a60172f34002d1015579a000d8805968d00048c00d2e680024201afd34000990423b1a0004a80805cd00024c078e868001240179f34000910423b1a0ce70502f2f880001022f85c340003f004541a0001e80ac40d00009406e686800036002b23400019013001a0000a8211d8d00004403f6c680001e02d8c340000e002669a000068211d8da710000be4428144e4897e00001bd20834014888b00006d382810be4c056d9100adb211a94000042d82b640000eef8909291100fd0e112fc0003780020d0e9201530c216c80006f42047980001ddf0a128af20201362079800067e6042d900048e59211b8001c0e6d0113a18031952019500034fb0203e703010fd440288000792f1407794603f9a8807eae08079800040e0105c70100b4e1100a2000081c020227430226b040441184014400036180818abc800d80006c9c2806738800ce708017a0019584104912100868c100288002db40208a1a2013b0c200438004c780409cca4010b344006c00076ce0811ae8802c000800a2000b77c1047bf100a2ea1000d8003aa6020a8642017c742000d8004116043306ca08e1b900018c03e1f06817fc540460820002880a55045000fc01b57068006c00777014153ae8004db0c10d1c080016805f964101758980012001ff14502200a808a68304450e200036010b5404038108082f8c40004801a0e2080e4014041f7200124430816f020001201fe66043306ca08e1b9010eac980003c38c628904402a808f22400006c1350d920002a036ae0d0001200eee0882b75900f789100001e077f10101d2498000180173f490360aa80010e400f244607dd84800009028254080745900f05e900000c03ea2410308a28087ed400749260c132080000304c1e8086025940edae20113fa319509c4000012df92c1405604800000c035d624150b4801883480000140014428000060369b340b9b8a02811100000080830a4805e51405022200c9c620000010339c0aa8fba2328cce27d42100⟩
def w34 : NamedWitness := ⟨.typeQ,1,[2,14,15],[3,3,3,3],752333,[3090,7612,3090,3090,0,46,0,0,0,790,0,0,0,0,0,0,0,0,0,0,0],unpack 19 414 0 0x61230003f6057a6c000fd8124630003f604876c000fd817a9700012a15ea4a00285855c3b8001411570dc00264055c3280101f157070002460100b8c45c17800c12056e4200198455b5a800a9c14f75c0004a853dd2800a16147dee00050451f77000733147dca00407c51f5c0006bb0402e3107d5e00304811ed0800661147a6a002a705a8042000b425e9cd80010c95c49c003ac2571258018249024bc85c1360060904f6cd80010c91f89c00609247e2580182491f53c0025d24092f207d4d80182411f89240609147db890182450d1410018b24345030062c90cf910018b2433e430062c9011ba4090714060931e608100b3090a220406093401b81009c0900cf54018250001ac40c123410da21e9cc001bc0579ec00012a25e7440004a8979b6000a1624028221e66c001e5056a86000ede05a9ac00342410264080212045c13000bfb056f0800050495ba7000141240990216e30000eb0501ccc85b7100060914101f216d58001824500a0880367445b3b0006090532480010d094c7700043425317000101894c4100040605309800646c14c0b00191b04077620044210f6cc00304813d2c00012a24f4440004a893cf6000a1624042410f36c0017c812dc6000d0904b6ac0034241002ec802c5041f53001204047c0800050491ee7000141140733207b30001824500348802ba041eb100018204101f207a5800182450160c803e6441e7b00010c043f480010d010fb7000434143e7000101810f81000406143d9800646c10f4b00191b0434500011cc50cf9000794242f4000111490bb50007662424480009c0508f7000270241a280009c01066f000270241008002e68903e700084b2405e800212c1015f00084b152fdb00226cd4bf2401869343cc90061a4d0076cc0cb10004c8142dab0021b05065d00009c040f4b002c54503ce401fc104052b002c5410146401fc1040480000a48506e904010500094604040200877c500fe4003f90403f0004104500f7800dcf1402910005b0500894004ac14017a0015801005c4004900401170093f610043800df414010500a9045003cc0252b1400ea0052f450038402e9a1400ab002b9050028800df4140099009c0450021c01d5b14007e0052f45001d402e9a15e607801e50d5b21e0030a252fc78000e894bf0900e78252fc0c0322cd1e61500609343cc2401844d0f30300c8b242887801880d006b4c0511e014e1240620300f37802590103cc301c26340c29300a22400d4090144900dee240510c070989028d0800f48018240403d14012cc102180800f42017fa0403cfc014f0900f3c003282403cd801c48900873001fd2401b7802aa890052200a98040147c03240900513005512400df80424890037500f970400dc8031bc90036f02a410400da40700c10036600e000400d8c0b4b89001c500f972400708031bc9001bf0284424006e4035d89001b600e002429b6a0006cc00dde1060ed404e990001aa01fcf340051c07372d000b701fb0b4001ec01a4ad000750002334001bc0cafed0004b01cdcb4000fc002bad0003302b5cb4000b40eba4d0002a01817b40009c1b616d00ad486a50240c1214002e216c809030485038b084bf024121b14798030304890a20240a75b423709041fa90186ac06b3480510240c12140a87301564a00f30906984502880c079414051030062c908450800a2240013140288500a785008714029e140d3c2001b0901a34500511801baa41de6a000d8904222500361c06711400d8502ef4500360c0373a400d820062c5003604091f14006c90247c5001b1c067124006c502ef45001b08018b14006c10247c50609140609100018e4182434002d3024b0d000b441239b4001b1038d6d000494072db40012302e6ed000484156eb4000990b410d00025415aa34000930688ed0002481106b4000910b410d0539d409c09012494c0002046752240003f00382d0000f4067cb40002502492d00006c02deb40001902500d00005416f6b40001101276d00003c0787b40000e02fccd00003416f6b65f80001dc4900d04888b00016621401d5302493201ce811a940000a1c15b20001199242a852025bd112fc0001f1c10428880429c42d900017290479800010d0905b088067b440f300019f5042d900064f050a200000e5341a4a202370001df4507980000e5040ed8201950004bbc1000b8c0639c80486c40510000a3d04034f3028cb2018ae100f3000461c105f24804ec4402880009f30428b3201dea100510003ec8102898800d80007941400ab20055e1002f4002ec4103fc08039ac400a2000b9a040d79200ebc10021c0037001034648006c000aaa040fe5200144001f78104df08032fc40036000fc30411d520106910006c0037001060ed40a35d0087a4c4215c40018c0f7fa0414ef500051010868501b19006866c000fc028a414003600e34c5042d5000d00c176784000b403f0f04002400f394502c71401f40c17af040006c03e7c04025a40522b10001200e294100a054288d840002406382041e1d5037e340000780e014d05469402b8d00001b04a2a2449ee200005401fd410001200ede0413964001fd304075200003c0c7a010213c80000c01cd30414fa500e8d3045c220000240a16c101825403de50041bc8000060373b040c93500f79407274200000c126ec10c9d540e80b008d34c00002591501404a14000006014905012850048a8800001406b7140373b00000302a24903101401e510025dc8000008064014018b402659200000103d905035954d375c8388ec4834660⟩
def w35 : NamedWitness := ⟨.typeQ,1,[2,15,15],[3,3,3,3],1348,[10,16,10,10,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 374 0 0x5c37000a2ae194005147ddc0010a3ee5001455c49c0044ae24b005247e27002923f12c01490290f4e6001856a8600060b5358003040c42e09800a040a42dc60002140442db88005140a42dab0005156cec0050a984c003494c0b001a080483db30014296e3000304b6ac0018205200a20fa98006040440f660005147ac40039205207a580028a3cf6002890f66001a487a5800d042f4000182176a000c104020006081f380030405e80018202be000c15b3440182ad9360089530110020a97ed803254bf24030296c920059479ad0004a1e76800e50f36c00e287992018042db40058a16d580405065d00182832d600a140f4b0038a07a10032503ce404928147600b14052b00b0a0291002450146404228082800f14040b00182031004020088201fc803c100fc000e0807bc00c1403d500082014880101008940082803ba0060401710038200a6800450043800828020a0201400f30080a007500385003840482801440041400990100a0043803c5001f801c2800ea024156c86c0552b641205094bf1b0144a5f8481f852fc0c0fd25b21e02e92d90302808f30a80a247983c02521e61e00290f309008487981818242d930029216c9204090654c00c4832a480a241440c00420799202c903cc6012481e61821a40a22405920289205a901446013080a21821a403d20070201e8a018100f4202248079f80c0403cf0029201e6c024900f3300208051180404021cc039200d9e01810051f00e0802898042400dd40182006e400410036f0404801b480a2400d980592006c60909001c50064800e100124006fc0e92003720189001b60164800d982424005340c620028e11b1000bd04a68005d00704b9a0005b809c40021c0122000f603ad00072010083d40006f0b668002b80484001440e020009614510003f097887140003309e891540002d081880015058c530a108c0002702b0b528120a256c809051297e0488494bf00c064a5f8020d2479807028a3cc0281c91e600c0e48f300207243cc0905121e600828508dc240a483cc060114084032a08031419503040a0a20484c905100404481e6121b240f30202920798081c502882408281440607140a20104920288481c90144040e280c800a2242828051020a14021c9010a010e08289006c240e28088003624362801b0e041400d850392006c181c5003608022801b021124006c90892003638105001b140e4800d860714006c2008a0036084450a281440006390a1a001b080c5000b640a68005a60214002d10a0a000d885450004a426880024a081400123050a00090875100026476280012a17143060001260114000920d8a000488ec50a281440000810a1a0002281cd0000fc08680007a13240002509120001085910000741a48000360f24000190f920000a8f4900004438480001e1e240000e0f1228500000d0a9a12a222c0001ca1ba1a94000b4ab640003c5109016112fc00050214a013216c80005042d403a40f30001a085b2001514224046e000614195000a0a1120144000b0a182046201e600030418405c402880002085481008028800181031001b0001450090041002f4003020e20162005100060420403440087000408248006c000e282480051000e084480708006c0014106900d10006c005021450428078c0018c1280833407a0002880e2501202710003f00a82001b009c50c204910002d00f820850002400f0a0d50078004c2a48000d80641006816405b200024024040fa05903ac8000480b810a2821403e60000f0940434a01100001b06c4807014d00002a04c10001204e481f406a003308d40000782204414000060058447a010c1dd000012070107e80b4051400003025041fa02f03c10000060b810ea81b4000009089a084000006019203501e8014800001408280000801240ca01c800000c082835405a0032000002028a0650088048800000428283d401a16f22e020640⟩

end OMA.Reid.M2.CaseCheck.Kernel

namespace OMA.NB
open OMA.Reid.M2.CaseCheck
open OMA.Reid.M2.CaseCheck.Kernel (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35)
open Classical Finset Function Fin.NatCast

def leafWitnesses : List Kernel.NamedWitness := [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem bench_all : ∀ q ∈ leafWitnesses, Kernel.checkFast q (Kernel.groups 3) = true := by
  simp only [leafWitnesses, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> decide +kernel

theorem leaf_shape : (leafWitnesses.all fun q => decide (q.kind = .typeQ) && (q.special == 1) &&
    (q.floors == [3, 3, 3, 3])) = true := by decide +kernel

theorem leaf_names : leafWitnesses.map (fun q => q.names) =
    [[2,2,2],[2,2,3],[2,2,6],[2,2,7],[2,2,10],[2,2,11],[2,2,14],[2,2,15],[2,3,3],[2,3,6],[2,3,7],[2,3,10],[2,3,11],[2,3,14],[2,3,15],[2,6,6],[2,6,7],[2,6,10],[2,6,11],[2,6,14],[2,6,15],[2,7,7],[2,7,10],[2,7,11],[2,7,14],[2,7,15],[2,10,10],[2,10,11],[2,10,14],[2,10,15],[2,11,11],[2,11,14],[2,11,15],[2,14,14],[2,14,15],[2,15,15]] := by rfl

set_option synthInstance.maxSize 100000 in
theorem leaf_cover : ∀ a < 16, Nat.testBit a 1 = true → ∀ b < 16, Nat.testBit b 1 = true → ∀ c < 16, Nat.testBit c 1 = true → a ≤ b → b ≤ c → a = 2 → 
    [a, b, c] ∈ ([[2,2,2],[2,2,3],[2,2,6],[2,2,7],[2,2,10],[2,2,11],[2,2,14],[2,2,15],[2,3,3],[2,3,6],[2,3,7],[2,3,10],[2,3,11],[2,3,14],[2,3,15],[2,6,6],[2,6,7],[2,6,10],[2,6,11],[2,6,14],[2,6,15],[2,7,7],[2,7,10],[2,7,11],[2,7,14],[2,7,15],[2,10,10],[2,10,11],[2,10,14],[2,10,15],[2,11,11],[2,11,14],[2,11,15],[2,14,14],[2,14,15],[2,15,15]] : List (List ℕ)) := by decide +kernel

theorem leaf_edges : ∀ x y : Fin 5, (y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)) =
    (Kernel.edgesOf .typeQ).contains (x.1, y.1) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem leaf_main : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H2_R1.H1
  intro b e5 cs hcs hmono hsh cE okP
  let cN : ℕ → ℕ := fun a => cs ↑a
  have hcN : ∀ a : Fin 3, cN a.1 = cs a := fun a => congrArg cs (Fin.ext (Nat.mod_eq_of_lt a.2))
  have hmem := leaf_cover (cs 0) (hcs 0).1 (hcs 0).2 (cs 1) (hcs 1).1 (hcs 1).2 (cs 2) (hcs 2).1 (hcs 2).2 (hmono (by decide : (0 : Fin 3) ≤ 1)) (hmono (by decide : (1 : Fin 3) ≤ 2)) hsh
  rw [← leaf_names, List.mem_map] at hmem
  obtain ⟨q, hq, hnm⟩ := hmem
  have hsh' := List.all_eq_true.1 leaf_shape q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsh'
  obtain ⟨⟨hK, hS⟩, hF⟩ := hsh'
  have C : Ctx 3 1 q cN := by
    refine ⟨by decide, by decide, by rw [hnm]; rfl, hS, ?_, fun a _ => (hcs (Fin.ofNat 3 a)).1⟩
    rw [hnm]
    intro a ha
    interval_cases a <;> rfl
  have he : ∀ x y : Fin 5, e5 x y = (Kernel.edgesOf q.kind).contains (x.1, y.1) := by
    rw [hK]; exact leaf_edges
  have hfl : ∀ r < 4, q.floors[r]?.getD 0 = (fun r : ℕ => 3) r := by rw [hF]; decide
  have hok (j : Fin 7) (r : Fin 5) : okN 3 1 cN j.1 r.1 ↔ okP j r := by
    unfold okP okN cN b
    split_ifs <;> simp
  refine ⟨wF 3 1 q cN, ?_, ?_, ?_⟩
  · intro x y h
    have h : (Kernel.edgesOf q.kind).contains (x.1, y.1) = false := by rw [← he]; simpa using h
    unfold wF; rw [if_pos y.2, h]; rfl
  · intro r j h
    unfold wF
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    rw [if_neg (fun a => h ((hok j r).1 a))]
  · intro X hsupp h0 T0 T2
    have hX : ∀ u, X u ≠ 0 → Val 1 u := fun u hu => val_of (fun h => hu (hsupp u h)) (by decide) (by decide)
    have hd : ∀ (u : Fin 7 → Fin 20) (j : Fin 7), dd (k := 3) 1 cN (fun r : ℕ => 3) u j =
        if j.1 < 3 then 1 else 3 -
          #{a | b (cs a) (j.1 - 3)} - #{m : Fin 7 | 3 ≤ m.1 ∧ u m ≠ 0} := by
      intro u j; unfold dd; simp only [hcN]; rfl
    have T0' : ∀ (u : Fin 7 → Fin 20) (j : Fin 7), j.1 ≠ 3 + 1 → u j = 0 → #{i | u i ≠ 0} < 4 →
        0 < dd (k := 3) 1 cN (fun r : ℕ => 3) u j → dd (k := 3) 1 cN (fun r : ℕ => 3) u j * X u ≤
          ∑ v, (cA (k := 3) u j v + cB (k := 3) u j v) * X v := by
      intro u j h1 h2 h3 h4
      rw [hd] at h4 ⊢
      refine (T0 u j h1 h2 h3 h4).trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
      unfold cA cB
      congr!
    have T2' : 3 = 3 → ∀ (u : Fin 7 → Fin 20) (j : Fin 7), 17 ≤ (u j).1 → (u j).1 ≠ 17 + j.1 →
        X u ≤ ∑ v, OMA.NB.cE (k := 3) u j v * X v := by
      intro _ u j h1 h2
      refine (T2 u j h1 h2).trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
      unfold OMA.NB.cE
      congr!
    have main := named_lp (k := 3) C (by have := bench_all q hq; exact this) hfl he hX h0 T0' T2'
      (W := fun u σ => ((univ : Finset {l : List (Fin 5) // l.Nodup}).image (·.1)).filter fun l =>
        l ≠ [] ∧ (∀ z ∈ l, l.headD 0 ≤ z) ∧ (u ≠ 0 ∨ 3 ≤ l.length) ∧ ∀ r, σ r ≠ 0 → r ∈ l) (fun u σ l => by
          have hi : l ∈ ((univ : Finset {l : List (Fin 5) // l.Nodup}).image (·.1)) ↔ l.Nodup := by
            rw [Finset.mem_image]
            exact ⟨fun ⟨x, _, h⟩ => h ▸ x.2, fun h => ⟨⟨l,h⟩, Finset.mem_univ _, rfl⟩⟩
          rw [Finset.mem_filter, hi]
          exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩)
    refine lt_of_lt_of_eq main (Finset.sum_congr rfl fun u _ => ?_)
    refine congrArg (fun z : ℤ => (X u : ℤ) * z) ?_
    unfold rowE
    refine Finset.sum_congr rfl fun σ _ => if_congr (by simp only [Cond, hok]) ?_ rfl
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => ?_) ?_
    · unfold wordE
      dsimp only
      split
      · rename_i h
        rw [show (l.zip (l.rotate 1)).filter (fun p => !okE e5 cN u σ p) = [] from h]; rfl
      · rename_i p h
        rw [show (l.zip (l.rotate 1)).filter (fun p => !okE e5 cN u σ p) = [p] from h]; rfl
      · rename_i hn hs
        generalize hm : (l.zip (l.rotate 1)).filter (fun p => !okE e5 cN u σ p) = M
        rcases M with _ | ⟨p, _ | ⟨p', M⟩⟩
        · exact absurd hm hn
        · exact absurd hm (hs p)
        · rfl
    · unfold fixE; rfl

end OMA.NB

theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H2_R1.H1 := OMA.NB.leaf_main
