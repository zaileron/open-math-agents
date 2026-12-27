import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib

/-! # Named LP leaf Q3_2.1: 36 checked witnesses. -/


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

def w0 : NamedWitness := ⟨.typeQ,2,[4,4,4],[3,3,3,3],15240,[60,48,48,48,0,0,0,0,0,0,12,12,12,0,0,0],unpack 13 383 0 0x887a000185885f0001818751000185871b000181860d00018185f20001814bba0001854b9f0001814a910001854a5b000181494d00018149320001810dad0006150daac007950da88003150da64004950da40007950da1c003150c840006150c81c007950c7f8003150c7d4004950c7b0007950c78c003150ee08006150ee05007950ee02003150edff004950edfc007950edf9003150c8e8006150c8e5007950c8e2003150c8df004950c8dc007950c8d9003150efa2006150efa1c07950efa1803150efa1404950efa1007950efa0c03150dd12006150dd11c07950dd11803150dd11404950dd11007950dd10c0315876c000185862800018184e40001896f60000c096e1c0005416cd800018963fc00048d59dc0003095898000301575400030d54cc0006014fbc000e494d3400018d3b7c0002453a3800024938f400024135280000c132a00003c530180003c11d1c0001811bd80001811a9400018112fc00018d107400018d5c490004815c2e0004895c130004895bdd00060100c2003045b8c0003015b710009094c5c0001814c26000a854c0b0006011f89000305008207db8000a147d4c000c047c74001814030800c107b30000c047ac40024143d980018043d2c0018043b10001e2402540ea90005490062006040e580006010e3d000d890e220001950e070001950d80000785009503594001514060800610345000180433e40036143378000654330c00061430f0001e0402540c210005410182006040bd00001810bb5000d810b9a0001890b7f000195097e0004950095001880061025200006040254006200184092d0000c1091200049508f700049506c000060506a5000615068a000495066f0004950032016c800121411b8002a54114c00125400c80438000601041d0006010242010080006040f9c002a540798001254072c00125406c0001814065400182405e8002a54057c002a565fe30002365fd10002465fad000b362323000246231a00024622ed000b340fd07998c0108d03f41a9a300653415305b38c011ed054c130230078b432bb000c5432a90015542dab000c542d9900155428e30023b4289b00035423d3003c341e7b0003540a740528c00aad066500f930003340a3b000954046500125403f900125403c3000cc4003400bac00b5101f5002130005c4013b0051c69c478002369c43c0053622c840024622c3c005340fd07981e0108d03941a94780683414505b21e0120d051412fc7807c3437b3c0095437b2400c5437b0c015542d93c009542d92400c542d90c0155428878024342882400354019408dde00f0d07989000d502d5014478027341b1403cde000cd012a500195012930085500f450019500f330085500d9e0031100a3e00b5101c5001b780094400df804b469c405002365f805002340e30798024108d03f41a940905eb411f05b2024120d00b412fc090b2b437b0300c5437b0200f5437b010125432a0300c5432a0200f5432a010125401b40a2024054d0a200c00d508dc240e4d07980c00d5036d01440901ab40f309066540a2030095404a450155404385015540360901b4402889030440974006c2405710065000d8905a441584a71000118100630128897e000118104a2222c0005214079001e300a0802211a940002804091000c216c800006140910012301408050112fc0003e040e8800a10b640003a041188052103cc000460401940241037b000240401940242032a00024040194024202d90002414049400b2028800001040a8802a102370002a0409080798000305024200d840654000901012500a8801e101440002a0403d404220108403cc001081006500908024100a20004204138804e10051000480401940181004a40024040908010e00090100650090800f3000605018400c080301002880018040f0800c10021c00420400d00021001b000100412080301000d8004804090805a10006c0024047b140de40006300c1340c94001680030d032500051000c34002d000234001b000c34021400048004910002400e950265000084018347b140ea40000780c03409940001b0060d0000f0008d000090030d00e500001800c340000c03a540c9400002c030d032500000a00c3477d40d840000090de3400005002340000300c34021400000804910345000001006441b1401e327b48a0e1282c0⟩
def w1 : NamedWitness := ⟨.typeQ,2,[4,4,5],[3,3,3,3],4176,[24,24,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 687 0 0xc1209d3000c080c1111c300040a1966001a11f35c003221b67800c5436ab0018a86d44003150da6400c2a1b43800c54367e0018a86cea006150c8ac0062a1903800c5431fe0018a863ea006150c78c0062a18ed000c5431d10030a845f60019508a3c0032b6261e00c26baa3c00c4d4cca80309a998f0031288b3c000a5e7b780068adc6f001911f1ee002221dc1c00c543b814018a876ff803150edf90062a1dbe600c54323b8030a86472803150c8e20062a191be0185432364018a8646b003150c8d300c2a1293c00c55a9aa800c8a6055004110b7ea0062a16fc2008542df7800ca85bed803150b7d50032a16fa4006542df3c018a851d50061508f6a00f2a0a554023d40f9a8048a81f2d80095b1301403135d50280626a66070104cd340e0089445824011267c8480425e7b090068adc61201911f1d2409221df4480c543be87018a877d0a03150efa0c062a1df4080c5437449030a86e88e03150dd118062a1ba228185437443018a86e88403150dd1040c2b2ff1b80145e66390308b5347207115b38e40c229811c81c4433039018a86606e02150cc0d8032a1981a80c543303300ca86606401950cc0c4062a11e9c80e5414a39014a81f272031503e4d4012b4178000626463000064b9960002016f60000312dc38000625533000204a7de000389459c00010288b000022401508628000594030876f8000204e8e0001049c7a00014937b00004120308366c00010a6a50000e24cf9000284925a0001811bd800019230180015245610001e4806129f34000c0ae0980018900622dee8002415ba70003023e3a000c042448000ca836000018506a500030208040006565fd1000c8cbf5a0031197e2400323118d00064622ed00188c4592001917998c00c22f31f80064411a0030c6a68c00102b6718030456cda000c8ad9a2001915b2fc00622b6568006456c89000c8828400c189811801015301a00188a6022003114bf2400622799f800644092003041e6fc006023cd6801844799b0018887a34003110f444006221e768012443cc900188865e2000950cb340012a195d80025432b20004a86552002150b7a80012a16de8002542dab0004a85b44000950b6640042a035408f4c0031a11c58006541e7b0008a832e800315065ac0092a0cac80065414a30018a8293400095052440012a0a248004540f930024a81f140021503e040042a07a10002540f390020a814f400095029c40012a0514800254056a0014a80ac200295014ac0022a029100045405190020a8091200315011dc0032a023280065404530018a8088200315010980062a020580065403f9000ca807ce0031500f540062a031400f0c009220175801e4402e2000ca805b20019500a440032a013b000654026d000ca8044a00195018a0042600491008280032a010080065401dd000ca8037200195006780032a00ca8006540171000ca8029a0019500ca0027600611004c80092a00948012540105000ca801c200495003180092a005e8012540099000ca800ea00495a711e001234e236002469c4600204d388a80709a7112002120190a710f002134e2180042403214e212004269c40c00488024222c84018680a4222c780104c45878009188b0c00123116120084622c18020480a4222c0c0104bcc0f001917980f00212019000863528f005096a51b00422d4a0600c440620b643c00c256c86c0108ad907801095b20900222b640600c440320030c4bf1e0141297e36016452fc2400c8a5f81806912d91e002225b23600444b643c010696c81801111e61e003223cc36006447985401888f307803111e609003223cc06006443cc7803088798d8061100c807987803090f309006221e6060184437b7800ca86f6d801950decf0032a1bd86006542d984014a85b2f004150b6520022a16c9e00a542d924008a85b23002950b6430082a04940a21e0061a1441200654092811bbc018342376c008a846e48019508dc30022a0f312006541957800ca832ad801950066032a600249065490062a0ca860065412680a23c00b241446c020a8288480195051060012a0a206010540f38400ca82a500f378018681e6d8059503cc90032a0798c008540f30c02ca81450801090289e0072a03140289b0021205112008540a218004a8144180395014610052a028bc016540516c02ca80a2480295014460052a028860165404ab8018a8095580315012a50032a0253e0065404a64018a809498031500f4e0092a01e8a00c5403cfc018a8079c8049500f330092a061400d9e00622061400a3e00c220147600c540288c00ca80447001910088b0032a010e60065401b84006a8275001b7801888036d803d5006d2001aa00d9e0095401b18006880361802550052e0032a00a56006540147c00ca8028980195060a001bf003110037b00c2a006de0065400d8c024a800e700495001cb0092a0037e00654006cc024a83050006a80908800d380215001a10022a003360044400654010a800c780215001620042a002b2004440054c008a800a680215001470042a001ec00444003cc008a8006d80115000d2002220019e00454002dc008a8005700115000ab0022a0013e004540024c008a8004500115000870022a000f600454001bc008a804500019801088003180315000570022a0009600c5400108018a8001f80315000330022a0004e00c569c40a0048d388120091a7102008134e20381c269c4060084d3880a0409a7101002120190a7100c02134e2008024403212fc058043405212fc04808265f8050048cbf008009197e00c04232fc010102405212fc0080825e600900c8bcc00a01096a50280422021000c635281203896a50040622b6405008440620b640480c256c8050084ad900601115b2004062297e05016440520030c4bf024101297e01806452fc01034896c81401112d902402225b20280824b640100888f301400911e602401223cc038084403203cc02804247980300488f300200910f30280c221e6048184403201e60280c243cc03018887980206110dec28032a1bd848065437b0500ca86f60201950ca82c052a195048105432a06008a86540a02950ca80c022a1950100a5432a01020a81250288090186851006019508dc28022a04140186046e12040908dc0c032a11b80804541e60300ca832a140195065424032a0ca8200c2419503018a832a020195051028082a099405102404120a201806541440200ca828802041503cc2c032a079850165415280798480c340f30300ca81e604031503cc040b2a0510580c240a20a024a814412049502880c062a05101006540a201024a80a21602950144280b2a028848165405103014a80a20402950144040b2a0252500c5404a49018a80948e0195012914032a0252180c5404a41018a8087120495010e1c062a021c280c5404383024a8087020495030a006c12031100a228062a061400a2240c220144080654021ca00ca8043920191008704032a00d858035401b0a01ea8275001b09018880360c00d5006c1404aa00d810034401b01012a8028940195005124032a00a22806540144100ca801b140615060a001b120311003614032a006c081254006ca024a800d920495001b14032a00360812540063a010a86050006390308800c6e01150018d40222003198085400631010a800b52021500169c0222002d280454005a3010a800b420215000da8022a001b48044400361008a8005b40115000b64022200168804540024a008a8004920115000914022a0012080454001ba008a80037201150006d4022a000d8804540012a018a8002520315000494022a0009080c540009a018a8001320315000254022a0004880c5406212fc0000c3404a111600012340920030c6a50000c1201905b20000c120610030625f80009090188079800030d0ca800062a16c8000c5428800004a8045023700028480650195000184828800051503cc00102a05100012540da8028800063404a400188808700031500f300062a0144000c440328010e00064400d80024880c50006c000c889c5018200f0c2a02000c605401060a000b400111060a000a200111000d8004220016801844001b0018a82450001200088830500009001088001080715060a03c40000780a8681c5004200003600c3402280001e00c440003000c68000480515030a0000300111048a000018021100002c0e2a07140108000014030d060a03c40000090a8680450000050188800008018d00000c0a2a04140000080622091400000404221214008851020b4085a00⟩
def w2 : NamedWitness := ⟨.typeQ,2,[4,4,6],[3,3,3,3],58608,[240,240,144,240,0,0,0,0,0,0,24,24,0,0,0,0,0],unpack 16 553 0 0x2548800060546c50000602b8218003c056f980003008f9ae0003010db3c00242a1b5a000305436ab000f0a86d440012150da6400482a1b480005454368700090a86cfc0006150d9d400302a19158004854321000060a8640e001e150c7f800242a18fa800905431ec000c0a863c60012150c768000c2a18e88006055eaa88003048f8f70016890ee08000c2a1dc0a003c543b8080030a876ff800f150c8e500062a191b8001854323640030a850310009150a05f000c2a1293c0063541df880048a83bef800615799aa00821ad4d540081b56cea800f368086a000315010d1000f2a0219c000c540432c003ca8079500011500bca005c2a010d4004054014280050abd548c006091f1d2402d123dce48014243be880030a877d0e00f150efa1800c2a1df42803c54374470018a86e888003150dd10c00c2a140a3002454281450030a84a41201155077d180122a0efa2801855e663901e06b53472023ad5b38e406d1a024dc000c54049b7003ca80936c003150126d400f2a01e1c80185402eb900eda80427201515004ee401e2b0c5000018361390000304b7b000018056e1c0000c0ad9b000024053ef0001986a69a000180d49680000c0290480001814edf00006029d1c000150938f40002a026f600001814d4a000060099f2000030132a00003c0a6030000780474700006068dec000180d1a94000301a2b0800054144bf0000906883a000120d98160001e0311cc0003c1403c10003045c490000602b85c000c025704c001804adee8001e0100f04000c116e300001808078216dc4000602ad9d8001e014cfe0002a0299c600054153248000302a63b80006094c5c0000c12984c000a815302c001200807820006083f120000c047db80012048fa980024091f1d0003c1201e08001820f6600003011eb1000540a3cf6000480440f8000a80881180015050fb700024121ecc00090043d2c001200876200006150ea90000c2a0061400782072c0000f0100f0a071e80006010d80000122a000d40d65000108a012140d140002a1219f20009c1430f000048a861080009010060a0060202f400001828084502ed400030084bf00006150078a04a40000301092d000242a1224000305423dc00060a8360000180906a5000242a0d14000305419bc00060a82d900006010060402370000c0504380000c2a083a000182402410080400030040f9c000f0a80d80000c0501950000c2a02f40007854057c000f0acbfa200078d97eb400021b118d0001e3622ed00008680f031e663000502b534600480d6a52400131a00f1002b862d9c60001014c08c00e41a980d0007e353011000fc6a5fb600020d4bf2400611a5b4d0000234b69100004680101079bf0010008f35a00150d0f48c00311a1e8d000e0343d11001c06879da00210d0f36c00341a1e64800c23432f100060a8659a0004950cac800092a19548003c542dea00060a85b7a0004950b68800092a16cc8003c5405a2814718006034289b0003ca80fc5023d3000c0684716000795079ec00152a0cb58002a5414a300258a8293400030d0524400062a0a2d8001e54144900030681f26004f9503e2800242a07c080048340f4b0003ca81e7200150d029e800061a05388000c540a3b0003ca81452000615015a800241a02b08004854052b0003c680a3200150d0114c000c2a02208001e5403e700030a807aa00079500f0c000c22019500018540242801758007844022e000c0a8044a0018150084c00602a01050003c54020100078a803ba002d15006e4000c2a00cf0001e5401950003ca802e2000f150198a00276003611004c8002d2a00948005a54010500138a801c2002d1500318002a2a005e8005454009900078a800ea002d1588b2100201b1163c007c3622c3c00656c458480130d88b0300451af303c00a9b409318d4a3c001325a946c00086b528180008d022862d90f0000c95b21b000e1ab6406001a340062097e3c01bc352fc6c00e06a5f81801b8d1e615004e123cc1e007d243cc7800dc68798d80180d0f30f00115a1e606006e3437b3c0078a86f618009150b65e00062a16c9e005a542d924000ca85b230007950b64300242a042140a21e00709a1441200125408a2811bbc015f34237240018a83cc4800495065490019aa084140511e00481a0a212000c541440c00186829d500f37800d8681e6480019503cc3001e2a051120012540a20c0024680a2f000f0d0144900032a02886003c5404a940018a809510006150129f00272a01ea200285403d3800eca807a280071500f3f00322a01e7200285403ccc00f8a805ed003678004e8809040028f8033048036f003a95006db00052a00d9e00425401b0c0030a8028f800c150051300032a054140037e007222006f6006a5400dbc0060a801b1801e15001ce003c2a00396007254006fc0060a800d9801e150990a000d5007a0d97e02403c1b2fc028033b65f80300906cbf00202b0d7980240841a05eec6a502401692d4a008028356c80a003068114316c80901804ad90020100d4bf0280361a97e048225b52fc01012868f300e025091e601403ba21e6050060343cc090128687980a009ed0f300404a1a1bd8080185432a090018a86540a007950ca8080092a19500803c54084281440480cf34288030018a81145023709026a6846e060019507980c0062a0ca81802d34108280a20480903414403000ca8201500f30901e0681e60200c1502880c00c2a05100801254051090060a80a20200c0d01291c0062a0252300185404a4500b4a80871600b15010e2403d2a021c38020540438500e8a80870600b15010e040402a01b04803944048200144480ed2401b0a001ca80361202535006c140272a00d80801854014450078a802882001950036280372a03eb400362407222006c2803c5400d8100f0a800d9401c95001b2403c2a00362803c54006c100f0a84c85000639042068084129c40000180809c30018112fc0000e40404e1800c0888b0000720a0061000f0600382003208d4a00006c056c80000308806c4005418026080162225f80002ec100306009c10b64000138080603000610040040f30000a602024140dec0000c02024140ca80001202024140b64000120a144000048540481002d0408dc0004202009140798000240a006140030600f0101950000f0080d8500181000784051000021020421400a840090100f3000108080b45003c0805100006004084280060c00304009c1005100010808030500438001c8080305003cc001c82807840060100210400a200042020120801b0200438003c010030800c02007808006c000f004018280120801e02000d8003c0109b0a02404013818519040018c0a6e020751400168001e1a0751400144001e1a001f800303400c20001b000181400c2003c0c006020005a000c010009000682a000d801d854001200380a829850000900060680010802115085ea05a640000780570681585000a1800036000c24027200001e002434000240100a80c850000180018881385001218000060024240000b0108a81505000e1800005000c2427628160900000241069a013900000140121a0000180805405c280000100244409c280090c0000040121202a1400606405020dde886eac0⟩
def w3 : NamedWitness := ⟨.typeQ,2,[4,4,7],[3,3,3,3],1473456,[4512,4992,2736,2832,0,0,0,0,0,0,1680,1680,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 20 364 0 0xa389c003e42746dd8007c84e72b2000ff07cd124001fe0f959dc0036c272b058006d84e365e000ff07c587c001fe0f59a3c001c81eb3280003903d61eb0007207ac358000e40f1ce3c001c81e39a80003903c6eeb00072078dd58000e40fb2e15001a427658ca003484eb4508006907d5461000d20fb4241c01a42768123803484eb4b86006907d5530c00d20f01110906d9e001740f0dad0006781e036c120daac003181e1b510015183c03d8241b4c8014283c0414241b480006303c3687002a30986cfc004860f01ad0906cea003ea0f01110906456001740f000609064200033c0f0198090640e0018c0f0c7f800a8c1e01ec120c7d400a141e020a120c7b0003181e18f18015184c04b02418ed0008b83c07d42418e8800d683c3b8200069098770100120130c8e5001a41e191b8003484c3236400d209d40f0c00d2170efa2001a41e1df43004804c3744700690786e88800d20fa7115001a42e025440034e3c04a46003e4786d680000c150d9f80021c2a1aa18000905434d7000120a8672600024150ce04001202a1993800090543315000480a8640e0003c150c7680021c2a1819800090542fc7000120a85d0600024150b85c000482a09d38000f054139e000060a8272a000f61504dc4001202a099d8001e0541332000060a82652000f6150261c000782a04bf0000305409750007b0a812a200090150246c000f02a04890000305409090007b0ad4021000d2090ee05000182a1dbfe0016854064820f335400c90342df8400348a85bec00069150b7d5001a42a021a8001a4540434400030a808670009015010cb0005a2a1df4380030543be85002d0a86e88601a4150192083ccc7203240d0cc0dc00d22a1981a001a4543303300690a8093700069150126dc000c2a024db0024054049b500168ab7b00001dd05589800019e0aaea80003541553300003d84a7de000168014aac0000b40a747000001804e3d000003008dec000084091a940001080a01bc08004b022e24800096015c2e00015012b82600047a256fe00001e04adee80003c0900fc0400258116e300004b00807e0216dc40009600adab000012095b3b0000240a99fc00006005338c0004742a6130002e8094c0b0002b80201bc08004b020fc4800096011f6e000150123ea60002a0247ce00001e048f8e80003c0100fc0400258107b300004b008f58800324051e96000024123cf60000482440f80000c008811800018010f660002b8021e96000570043450000b102867c80016215002a0a05e800010e010bb50002c4032fe880072036231a000e40680348116ce3000c300ad97e000c0114c08c004141a980d0015d8153011002bb06a5f92001020d0162080f37e001b6050f468005941a1e88800b28343cc90008106865760005a150cac8000302a195480021c542dab0002d0a85b4400018150b6640010e2a0252140a38c002701a11e9800a98541e7b0001e0a832d60006f150528c000fc2a07a1000120540f39000b10a80a44000421501464002c42a023b80006054046e000198a80816000181501008000662a00ee800144540132000108a80252000211500318000062a005e80000c5622c7803050680e05b1a9478006a5480ba0416c87800930480372c12fc78050bb685b24801501502ac0a0510f000d20d08dde00ccc2a0a23c01f20540f37804698a806cf004b2b500a3e00d26ea00dbc01852d400df803e25a89018500a442000354028503400588016d0a800a3802ce1597e0240c881201a3ac6a502403c0d20312105b202401f8120244704bf02410eb5a19501808d05432a0101998a815605028809006306846e120666150510240f3c2a07984826dc540438900288a80870a00d695010e04007b2a01b0481321d402889033eda803612062a7500362412ccea240614029108000c720a140d0016a405b42b2fc00033d80622c00067b0280468400a441002fa046a5000045002b64000094844059420018c0c026a0401628112fc0002a8008056010b640003140080a20400dd8081e60001ac804009628014a080ca80005a00200511400a50405b20002c4050a2000019e2a00b11400c60400720102370000ea0083cc0000cf15006f0400b401019500016e0080948500390080a2000060004024c28045c0403cc000c600201201401680201440002dc01006f0600b101005100049b00808700052801003b4a007980043b0501380800d382005f7080144000a9204018c20005408015182004380049b0100ae0800c6020053408006c0016c80400fc20043b04001b000a0202110a140558080261030006304f110280ab050041418002d00484804055828020a0c00144024240a001b0011b84408702003300c000b400e640a0012000530540b5828000d80000c34077428058e100004800d440a05821000e706047b8100009004c200851d85035f4200003c066bd34031428023a100001b000961a0000c001e854042c2800006003844403882800005008b84428ec281aee100ced660000129e220900000800f42a02161400000401c22203de1401830641088213bbd093c3f80⟩
def w4 : NamedWitness := ⟨.typeQ,2,[4,4,12],[3,3,3,3],288792,[864,816,360,864,0,0,0,0,0,0,240,240,0,0,0,0,0],unpack 17 409 0 0xdad0003c010da4000ca810da1c0003010d9f8000c010c840003c010c7b000ca810c78c002e810c768000c010aa4c007e0502f1c001f810ee0e0003090ee080051090ee020099090edff004e090edf6004e090edf30003090c8e8003c090c8e50099090c8df0003090c8dc0031890c8d9008a090c8d3005e890a3aa00858d08f6a00258d052aa011bed00f2a008b910086a0077510efa24003090efa2001e090efa18099090efa1404e090efa0804e090efa04003090dd12003c090dd11c099090dd114003090dd110031890dd10c08a0902d924006090a38e40600d0528e40336d00f0e40b11100bae4025910084e4028916f6000036014fbc0006c0d4aac0001b053a380001e0d38f40001e0d3528000150533e40000f0d180c000360d5c2e0004e015c1300048c55bdd0006605001820024045b8c0002401015c216dc400054156cec0004805309800108447db80004b447d4c00027447c740019814006080090107b3000090047ac4001b0043b10000cc143aa4000cc2406f080060103960000600406f0800601038f40006004360000060143594000601407f880d1400004810cf900084050cde00009050cc30000f050c3c000180100242030840003c0407f880bd0000048500ae202ed400162042e6800024042dfc0003c042520001142424b4000e424244800198241b00000fc041a94000e4141518000182411b80009c2410e00003024100800264240210803e7000120501b00000609017a0003301015f0003309012c425fd10004e365fa400012365f9b000cc365f92000c0465f890017a3404b1088c6800138d88b9000048d88b6c00330d88b4800301188b24005e8d01b041e6630027c35a9a3003ae34039105b38c00d20d4c08c00d50d4c0680037914c04400378d0cc0c00108d0cbc4007e0100183032cd001bc1432bb002040432b2001741432a9003a8142df300042342dea001f8140060c0b6f4006f050b6ac0081050b688005d010b66400ea0108f4c00888d065ac00228d01b05014a3004bc140c014017a300f9300330040f39000e0340a3b0029454056a000023405610000234052b00026340519000da34049b00060440489002340404770000c440465001144404530018c0403c1001104006f01010bc00181101098008d010102c00031100fe400451100f9c00630100f04003d5001bc0403c3004204402eb00456440529403a8400213003a21401e60006c54017a0009c14013b00654440132000ae440129000ae440105000164400e10020a4400c6001564400bd00156440099000b44400750020a4622c7802044622c3c00fc3622c0c001e34111107981e01110d04a441a9478048f34135105b21e01350d0534412fc7806213437b240090242d97803a8542d9540036342d93c03842407e140b64900120d0b6460006150b643012c150a21e00b70d0a20900181508dde01170d0054501e624000c240ed14013cb014478054f241d414014a300f378042c240f30c006c3405178006c340510c006c3403d4401ec2400c1000f4e00bd0900f4500210900f3f00cd0900f3900240900f3600079100f33006a9100d9e004b1100a3e00d99103f95001b78017bc400df8056a4443b10001aa044d0d001a700420d0016200b30d000cf000a0d0003f000a0d97e0240810d044441e6009044434129106a502411acd04d4416c80904d43414d104bf0241404d0dec0c024090ca8240ea1501f85032a0300483432a0203b42432a0104b024288090312342880300605423709045c341e6030060240ed140220b01440903f3241fe14022e300f3090228240f301006c3405109006c3405101006c3400c10010e240c0c9010e1c02109010e140a109010e0c02409010e0800d91003040043810384240360900f6440288903304410754006c24025f1003624153110018e8036110fc04000639126034005a9029c34002da0028340009a0028340ab0c00ea129c40000a20404bcc97e00013f81010b3222c000546140661001b03002d0800de11a94000096056c8000114440a51002c4300b8844bf00002881003c4001e0c013210b640000ea040751001743005e840f300003d8101085032a00039c04042140b64000e7050a20000601501b02008a0408dc0006f010798000600500183011d0406540003c0102045008a08018c1014400018c040a2140240200d20403cc000d20101985004204028800129010198500060c0048201290401440012901021c1004a4000300403b54010e000e1c100fc5003cc003781406610032410028800324040d9040087000ad0100304001b0001381406c1003cc1000d8003fc0401214037810006c0040804276140eb840006300f9c3409c1400b4400690c027c10005a00b040409c1400b4400690c0b041000510027c040cf10000b4006e0d03305000310003030001b0042c040012002a04402d1401d8400bd0c051c100009005ac0400084003c34795140e94402cd0c0001e1b4e090546500006c0168240003c00143400024010e540001802a65411d1400003002d0d00002c00f0d058e500000a00d824795140f00402b20c000025b4e090000140050d00000c043950000080a995054c500000100243414d1403603187b08ebbc13aef00⟩
def w5 : NamedWitness := ⟨.typeQ,2,[4,4,13],[3,3,3,3],2004,[12,12,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 572 0 0x10cb300182f409800d1a999500c4a22cf003250c5780452191dc01890c8e500c48646f80624323640312191a601890c06900c485f5c80324223380312097e600c9037ce00c4811c70062408dfc0192f335401916a6aa0128ad9d500345302a8006216fc200d503280a554018d03e6a0176807950064402f2801a2010d401910050a0068d4cc0e062511609019286284824933e42409486e89206243744703121ba2281890dd10c0c486e88206242298902520c3c4806904da1406481cb1204a409489031204a4280c90252040c4bccc720645a9a390622b671c80d10cc0dc03a81940528e412681f2720ad403c3903220175c80d10084e4068802772034682f0000d3231800069732c00064aa660006253ef00019295580012900500110edf0003026f600006900500110d9b0002426a500024933e400124939e0004a492d0003d237b0000c91a940006482a800c8301800121158400184d3e68006056f740030a3e3a001890fb70006087620003243aa4001921cb0001290e3d000c4868a0007a433e4003d217a0001e90bb5000f484a40001a424b4001921224000c908040003083f4800324094036000030406400c406a50006083378001a4100800312036000069019500034bccc600645a9a300302b671800d15b2fc0068ad936001c56c89000e29811800d14c0680068a6022003452fc9002623cdf800d10f468009887a22004c43ced002621e64801310caec00f68655200c542dab003da16cc803150a26c003281ec018811e98006108e2c003083cf60018419740021a0450196b003c201d003600c40528c00c081f2600dd40f390062a051d800e1014ac0032824c00c8028c8006101224006880882003440426001a201ea800d101a801e1801f10328010980191004c800c8802520064400e100322006300191002f400c8800ea006440c84458f0062622c3c01a31161800d188b0900c8c45830064622c0c04a20c41e6078031a0c400c63528f00c25a946c0322d4a06019107a0b643c030d5b21b00c8ad904804c56c80c032214c018625f8f001252fc6c062297e1201314bf03018896c8f004c4b646c02625b21e02492d90300988f30f003447986c01a23cc2a01911e60f00c88f304803447980c01a21e63c03110f31b018881500f30f004487984806443cc0c062206502d978031204502d93c011216c8c019503e816c8601290a21e006680740a2090094818c08dde006480d408dc90064846e1804240ba03cc4800a407a032af000a41956c02120ca980109065490144832a18042418a0288f0092410a0288d804241442403120a20c008906280a206010904e8079bc046904a8079b6024903cc900c481e63008241ea00cc03cc3008480f40289e01548144d80e240a22404120510c008906280510600890568028bc02e90328028b60409026802892016901446014481f40144301d4807a70125403d14062a01e7e0315062801e72018900f33024a819400d9e01288051f01244028ec03220144600d10088e00688044580344021cc01a212500c80036f0062401b6c032200d9e00d1006c300688029700624014ac01a200a3e018900513006884940620006fc01890928006f601890036f006881900036300c48190001ce00c4800e581254006fc01a20036604890f282440006a80c1a0034e00cd0018f004881940016200c8800ac803540054c0222064000534019a0029400910014701e680069008440033c04220016e021101200013e00cd00066010880031808440015c0322000a200910004b01088002100e44000fc07220006601910002d00888001380e465f80904a32fc0280d197e010068cbf00606465f80203232fc0082510620f3004818d6a50280c883100318d4a0483096a50040c8ad901406441e82d90120c356c8030262b640081914bf02818885504bf024186a5f80604c52fc0106225b20501312d902409896c80a04c4b640102623cc0500d11e60240688f300e06447980503223cc0180d11e60040688798140c443cc09062205403cc0501121e60181910f300418880d40ca82412481140ca81404486540406540fa06540204a428809019a144018189025811b84812908dc0c0c4846e0206341e603032a03501950a00920ca848109065410084832a060a2405a032a0201b41440a06120c501440904920a201818905100808483140510040c481b403cc28174825400d807984842903cc0c0c481e6040a240f3010c1205105040901a8051048349032805101810902880808681440210240ca00a21412240fa00a21210a409a00a20607a405102061207d0051010852021c48489010e1c1848194010e140c48314010e0c0c48314010e040c4819400d8240f88051140c240288908620144080d10087280ca8043920344021c101a200d850191092800d8481f1006c1406880360203440144a01a200a248189005114068802882065400d8a0c2a1250158001b12062400d8501a2064000d8103120036504890328003648191001b140688194001b040c8800c7403543ca09100018e430682b40016a4068800b4e0354005a502220640005a3019a002d100910016841ea8005b40844002d9042200168821101200012280cd0004a80c88002520644001250222000908191000268188813400026412880012a044400093012200048831102612fc00024d026111600024d05600631a94000312b640001f106e00c312fc00061207c03cc00019a04d0036065400062409a006c0b64000c4846e000c2419500061204d00360288000c241ba00cc03cc001b483140288000c4843400d802880030901290006880d4010e0009880d400f3000988051000644021c00322006c0025104a80036001311528424000630091a1250188000b400c3424a03100014401868290000b40186800360095400120072215501880001200c3460a02500f180003c3909092806300006c091204400003c06120001801890000901ea831401200000c0309092804400000c091212500c6000014122460a02500d9800004b90902200000283090000100c48000060f5418a01100000080c48494032000000830910a94a22b2254c0⟩
def w6 : NamedWitness := ⟨.typeQ,2,[4,4,14],[3,3,3,3],64188,[396,396,0,396,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 16 584 0 0xf5fb800c64877070031890ee020063121dbfe00c6243b7d8018c4876f98031890ea990028921cb120063242e68c00c6484a4f003189799aa00631ad4d540063356cea802d96a605500144d0a3aa00631a11ed40094b414aa80318681f3500426d010ce00212a010d400c6540142801efa9ebe92018c90efa24063121df4300c6243be85018c4877d04031890efa04063121d5218063243960300c64866f02018c90cc304031921290480c625e6639018c6b53472018cd5b38e40c61a9811c80633428e39018c6847a72020ad0528e40c61a07c9c8148b4049b60084a80427203195004ee40ad6276f80006334dec0000c649b36000318d3528000949267c8000c6347470000c668c060004a4d1584000631b30ce0015aa624dc002b54ae1700031895c130006312018c85bdd000318ab74e000c6256cec0018c48f8e80031891ee700063121f6e0015aa439600018c4871e80031890d140004a5219f200031a42f4000129485da8000c69091200031820d80000c624010900d4a000630419bc000a54820100018c902a300018c32fe880031b6231a000636802441e663002526b53460029ad00c682d9c6004a4d4c08c0021da980d00094b53011001296a5f9200318d2d9fc0018da5b3680094b479e30006368f37e0018cd0f46800949a1e8880129343cff001296879da003ded0f32400631a195d80010b432b20008468655200108d0b6ac00085a16d100042342d99000846803f5028e3000480806350289b0018c0847a6000c6d08e2c0018da0f3d80129041974000c66832d6003ded00c6a003f1014a30010e0828b6000c6d03ce400631a0318c028ec00318a02b500063340561000c6680a5600252d0146400631a02208006e5403d5000dca807860018c500e580031aa01950006314094a8025240084c0018c201050006e540201000dca803cc0018d50077400632200bd000e704015600108280276007bd5004c8009a2a0094801345400e100294a8018c002115002f400422a003a8014a54051211163c00d83622c48010e8c45878018cd88b0c00319b1161200c63622c18018c6c4581804a4d031883cc0f00630d02d083528f00990d6a51b00631ad4a0600c6340c6200630c5b21e010992b643600c6356c82401296ad90180318d0318802c7312fc7801444a5f8d80630d4bf09004a5a97e06018c34b64780129696c8d80252d2d90f004a5a5b2060094b4063203cc4200c6247987800c668f30d8018cd018c80f30a803189018c80f3078018cd1e60900319a3cc060063343cc78031868798d80630d0f30f00631a1e61200c6343cc0c03186803f502d978029a485b278031890b64600632a00fd40b64300a6921443c016cb428824018c48024500c61811bbc0063240122811b920051341e624018c4832a48031890318a00c63014478042648288d80318d0510900319a0a20600c634129280318c03cde010992079b60252240f324018ca81e630018cd018ca01e6180318d0289e00c62a031940289b00319a0511200c624031980510600c6240517804a448105500516c029a480a248031890144600319a028860252240632801ea200422405a2801e9c011a240632801e8a00422405a2801e7e00542407be801e7200d6a405a2801e66011a2403678003f8818c40028f8003f480c650028ec00844805118052890088e0063120111600c624043a8010e6003f2408ba800dbc0094a401b6c0210a80367803189006c300a51200a5c00c624014ac018ca8028f8031890051300632a02d1400c68001bf008829033ca001bd803d8900c68001b78018c900363016b1205594001ce00c01204ed4001cb00cd9202114001bf00631200372008454009280036c00722409da800366019b2418c280f790001aa02209a0034e006354082a8041500016200181a002ac006354070a8002a60030340054000846800a680318d018ca000a500210d0237a0105400051c004268006900528d000cf00a51a0017a010834002dc029468004500210d0008700421a000de00843400198031888003180420d0005d00211a000ae00843400144018c68002580420d0004200e71a0007e01ce34000cc008468001680318d0002a00211a0004e01ce34063212fc0480c6365f806018c8cbf00a018cd97e0100319b2fc0180c6365f802018c6cbf00204a4d031883cc0120630d6a50280631a063106a50241291ad4a0080c6356c80a018c6818c400c618b64048252256c80301296ad90020318d4bf0280c61a06310056a625f812031894bf00c04a5a97e00818c34b640a0129696c8120252d2d901404a5a5b2008094b4063203cc0580c6247980a00c668f3012018cd018c80f300e03189018c80f300a018cd1e600c0319a3cc008063343cc0a031868798120630d0f30140631a1e60180c6343cc010318680c65032a09018c486540a031890ca8080632a19500818c542880902b568510060319503186046e12018c908dc0c0319a0f30180c65419503018ca8288140318d0318a00c6301440903de4828806018cd0510040631a079850252240c6280318c03cc2415a920798180c6240f30200c6680c6300f301018c48063300a20a018c48144120630902880c0632a031940288040319a00c74014428110520288482525405103018ca80a204018cd0318a00a202018cd018ca00871601089018ca00871204209010e1c0841203194010e140211203df4010e0c06b5203194010e040841201b048031c40288a0210480f7c002889018c4805102052890087280c612010e4818c24021c2018c880635006320010e080632401b0a0210481295001b090129480360a06315006c040a52a00a2500c65401449018ca80288a031950051040632a035b40036280ded20319400c68001b12088290252a001b0a018d103dea001b02039c90252a000d9406b490294a000d92063090108a000d8a0318900c68000d8600849001b080422204a54001b040d6920031d00635418c280ee900018e42521a0319402528000b520108d001698031aa031940016940211a002d2004234005a3018c680c650005a20108681ef50018e0002d0802134002da010868005b20210d000b4c0211a00168808434001ba010868003720210d0006c40421a00095010834001290318880024e0108d0004940421a0009180c63400121021068001340738d0002640e71a0004a80423400093018c68001240108d0002440e71a018d097e00007bda018d088b00007bda04a50018c635280007bc9018c8003f2004388b640000c604094a00948c4bf00009492018d00f300007bda031940ca8000319a031940b64000319a11b80018c24021180ca80010824063280a200018c240f7a80798001ef240632805100018c240f7a80252c01440006312056b4010e00018e2056b400f300018e20319000a20009492021100087000841204a500036000c612056b400638000d80031890678a037b4034998740440018c0ef1020ad5401088000b4007e8d056aa0084400051003f46818c40002d002946831850001b001086812950001200318883de500c62000048014a3437b280e7d00001e0072da09494008460000d80c6090000f018c120001800c6240002403dea818c500001804a448252500421800006025224129280108c00002818c121bd9406f6800001203ded018c600000a03189000010063120000181ef540c62800001025224129280210c000004129121291400c665e5c207ac483d1a0⟩
def w7 : NamedWitness := ⟨.typeQ,2,[4,4,15],[3,3,3,3],856,[6,6,2,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 532 0 0xa0bc00049918c000494fbc001014d34000490120edf0001140883a380008538f40010933e4000c52b080010929c40010124b4001091bd8001091a9400109180c000c115840010912fc000411074000419867000498937000495c2e000c95c13000c95bdd000c55ba7000255b8c0008903116dc4002056cec0032533f800085338c00095309800185302c002947c74003247b30002247ac4005043edc002243d98002143d2c0021434500032433e4003242f40003242ed40032425200012424b400124048011024480010404808f70004106c0000c902201a94001041a280011419bc0010408404020008103e7000c901b000089019500089017a000c9015f000c903125fad002065f890063622ed0050622c9006456cda004456cd1004456cbf001156cad000b56c9b004156c89005041f04c06800c54c04402b14bf6c00e105b12fc900c14b66d00614190011079bf0060418c1e6b400c505903d1a002840900f44401850f3fc00450f3b4028d0f32403850cb100145065032bb0040432a9005140940b6d000c107502dab003140c40b66400810310289b0020423940013415408e2c004d08de400cd079ec014102b0024065d002010310196b00d04195900504145b003041449002140f5d001540f4b004540f42000840f3900d540a3b00a940a2900184056a00434056100404114014ac020101488004501464034d01194015501128004101104020500fe4014100f78005500f54020100e58005500ca8004100a440175008b800c10089401d50540020a002041500080400850079800c10077402d5006e401f5005e800c5005c400810250013200844012900a54010500b5400e1010d400c60089400bd008d40099009c4007e00394090001d403a588b1e00ed88b0f003188b09006d88b06006988b0300ed0341e607806341900131a94780925a946c00a419002316c87807256c86c00a56c824012428c4bf1e03494bf1b01ad4bf09004d4bf03018d2d90f00cd01407985405247983c06247982401343cc7806443cc6c06243cc3c03243cc2401443cc0c06342d97805242d94801242d93c05242d91804240540b64301c9035028878023428824015410c08dde010908dc900550798900550654c004906549009506543004906500cc0511e01890511b014905109004905301440c01241d403cde028903cdb020903cc9004903cc600c903cc302550289e01490289b01150288900890288301c90145e02490145b019501449004901446008901443025500f4e00c900f45009500f3f00b500f39010900f3300d500d9e0111045005000a3e01890088e0069065001b780424090006cf00290051f00a902501900037e02890037b01890036f00b5003630189001ce0189001cb0195001bf00b5001b301950c50310001aa030d024000588073403400159005100153012d0014d01950014a00d107500051c05b40034803340033c0354002dc06b40022801340021c0134001bc04d40019804c40018c04d40012c08540010813d4000fc1054000cc05d4000b40744000a804540340002704d197e0240e997e01402997e00c06d97e00806997e0040e90341e60090635a940a00a40500631a940909256c80a00b419002316c80907256c80301452fc0a06a419001312fc0910252fc0301252fc010624b640503347980706247980506247980301243cc0a06243cc0906243cc0503243cc0301243cc01063432a09052432a0601240940ca81404d0ca808109023032a0106240d40a202408d0a200c049015010c08dc2410908dc0c05507980c04901301950402240d406540c04d0654040c901501440a043419403301440906241440301541440106240f30a08241d403cc2428903cc0c04902300f30201240f30109240a20a04540a20905240a20302540a20107240510a0624051090954051030124051020224114014404149024004389012404387025404385012404383042404381032403609044415000a224189065001b09042401b05015401445014400d8a0624094064000d890a2400d85012400d810624006ca0624006c90624006c50124006c106243140c40006390c34005a90954005a701b4005a504d4005a30654005a20334005a10cd4002da0144002d90134002d104b4001ba0134001b90134001b104b40012a04d40012904d40012108341d40002682510002644f500025417500024c1d500024810d05d0000910e4415003325f8000424150033222c00042409003302880111a940001056c8000624190053030802112fc0002040cc2d900008903400cc0f3000249025032a0005240940b64001490a200008908202370001041e60002241c80654000850a2004405100004106500f3000d24194042004402880004106501c803100510003040d401400438003240d4014003cc003240d0052004400a20004100d00900620021c00194110052008400360008103500d0001b001c909504100c300063069044140440005a0093441404400051009340c4000d8008103d0290000b4024d0006c04550c500012007c445408401ec07100009007045540b4028c0001e1a4906d00900001b03c901400003c0924000300224194000090089065005000006018906500000c14241b402400000a0f245540b40000090a340d0000014149000010089065000003022419401400000206241940000045090c53c089d10d00⟩
def w8 : NamedWitness := ⟨.typeQ,2,[4,5,5],[3,3,3,3],7344876,[23592,21246,10848,13626,0,0,0,0,0,0,9966,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 23 408 0 0x28eff0007cc93a3a4c001f324e8e2700028093a36ec000a024e58270003cb5795eec000f2d5ecb85400783d3b2c65001e0f4ecaad400237d3b29050008df4e5cfd4003cb5397245000f2d5c36cf0005cacf0dad00013774c36ab0006390f0da880038ac3c369900094d4f0da1c0003b43c367e0008df0f0d9d4000e4c4c32100009bb8f0c81c0052264c31fe0005cacf0c7d4003a5c3c31ec00084d930c78c0046204c31d1001551130c15c00004b4c2feb000012d30bf4000004b4c2e3b000012d30b85c002ca64c27720002a60f04cc8001c563c09120007158f024240012e13cba108004dcaf0ee080013773c3b81400639130ee020038ac3c3b7fc00f864f0edf90003b43c3b7d8008df0f0edf30028e93c323a0009bb8f0c8e50053494c32388005cacf0c8df003d8c3c3237000e2b130c8d90065074c04413483234c0044c4f0c07500004b4c2fb1400012d30beb9002ca64c2e6d400012d30b7fc00004b4c2dfe400b299309d02000a983c18e9400048cf04c02000a983c0ec9400048cf026e50001233c08e08007158f0102c000e0a3c03e70002274f00f45000e0a3c03ce4002274f8274c00285c050cb30000f1a16b50800044a44ba420004dcb10db3c000c51543699000639150d9d4001a9d54322b000a3a550c81c0001235431f500024a950c7b00017765431e30007b9d50c7680028e954303c000012d50c0cc002ca6542fc7000b29950ba9c00004b542e8c000012d50ba0c002ca6542e20000012d507548000a985413290004b855825de00285c05ad10800112910ee0e00237c54323b800a3a550c8df0005fa543235800a3a550c06c00004b54301a400b29950bebc00004b542e6b000012d50b9a9002ca6542e01400012d507482000a985413d9400048d504c020011be5412ffc004b8550237f0012e155e66a801319516a6aa0003b4456cea8006a7510b7ea0028e9542df5400048d50b7cf000bdc542db2800048d50b682000bdc5428ea8003f0d508f6a00341bd50c50900bdd057998e405328456ce3900997310a38e4023e85423d39015c3550528e4002dc55e608101c02d16a520401ce3456c881010cff10a220400705563c100001c8e975b4000021404001d6a1d1c0000075a5732c0000679040108b11bd80000a29c16e1c0000a91159a100000850557540002902255330000ea805524400000961403383213ef00002cd41482400001cb94edf0000395413a380000e5504011e820e3d000046be11a940003d582460300003fe6915840001b798400495129df00001dc41a7610000c061661300003018198310000c0625704c0007bc11001254800125445b8c000180c056dc400084d894ce300017ca44004952000495107b30000603011eb100021362430f000015d950c21000057654019bc502f40000195c10bb500020135410080001939597efc000c724623230012085188c68001190c622ed00075d7188b90000a904622db00082f7188b480024764622c9000ea8f101408907998c00076815a9a3002172116a644001879c56ce30023d7915b344002f5e456cbf0001a5315b26c0004acc40a2dec000ad0113023001665c14c044006b0bc52fc9000be0911e744001dcdc479bf000727311e66c000b95c43d110019a9110f3b4001177c43cc9000be0910cba00000dcd432df000315350b7cc001b04d42dea0000b5f50b73c001533d42dc60002e5750b6f4001807d42db4000670350b6ac0029c5d42da2000955950b6640031c854002705023d300073cc5065d0001dc414196b0007b9d500439940528c000921140f9300084c7503d0800064e540f3900067035029c4000d955405610003dbd5014ac0002b6d4051900067035010bc00046fd4042600011bf50102c0018e45403f90007c33500fc000054c5403e7000a033500f7800046fd403d5000adfb5001b170a7115000b592622c84001c03188b1e003d914622c3c00078f188b0900162dc622c18006799188b03003013c5e607801408916a51e00821445a946c0037a715b21e008baa456c86c00933915b215000694c56c8240012b31026d9104bf1e0049f0252fc6c0181ef14bf03002f82447986c00773711e615001c9cc479824002e5710f31b0066a4443cc3c0001d710f303002f824437b6000037350ded5001201542d98400359f50b65e001fe8542d960002a4150b655002570542d94800589750b64f002297d42d93000914350b649003455d42d91800bf9950b643003c585400624502377800839090654c001dc42419524007b9d500526940511e0001b9240f3780084c7503cc600064e540f30c00670350289b0007e8d40516c00270b5014490002b6d40510c006703500f5100046fd403d380011bf500f450018e45403cfc007c33500f3c00054c5403ce400a033500f360006ba5403ccc00adfb5054b714001aa00f90c440054c00017950014d0005ce5400528000179500147001a68540033c0001795000870005ce540018c00017950003f001a68569c407007224997e01c01c8915a9409009da915b202401fc3c405e19c12fc09007f4450dec0c00fe45432a03003f91501b55340a20240340e24054ccd02370902a18890510240bae5d40f309038fd1500362402514442382f500063905013d109c7d5400020413a97440045cc006d212222c0001b484500e82906a50000451d040458a40027842000580112fc00024b1812d900007d67043cc00043c501001a37400c16880b64000250114288000036fd500460c8007370408dc0004b00041e600006df810654000795f0402d33501440000e658100a0454001c988001c98403cc000936f0400479d00a200022c241006b8f40144000bc16040144f4004a400074dc100513d0010e0001d370403cc000b299500a5fd000a20003267040089440021c001d0f410085e1000125440036000587d04014dc5001b2a40006c000ffd8108b9514031159000f75cc0018c0794a01401f3250005a000fe1d1013cc54004c8d00014400bc610400360008f811000b400594c44001b00078f9500b0414000480050b84404662500441c40007c5300009001bd741007cc9400021003f8744226ec500c456400007800f75cd00e845400a10d00001b00bc610400048008f8110000f00594c44000240078f9500b0414000060050b84404662500441c40007c5300000c01bd74100002c00013540000a00004d506cd81409378d00475a4c29e8548000024b163f1400001008821100ef2943e392881f8dc8488dfdc0⟩
def w9 : NamedWitness := ⟨.typeQ,2,[4,5,6],[3,3,3,3],59184,[216,216,120,216,0,0,0,0,0,0,24,0,0,0,0,0,0,0],unpack 15 564 0 0x5c10c002a1436b40003150daac003c5436990009150c8ac003c5432100006150c81c00605431fe0003150c7d400545431e3000f150c74400305402d220977801e01a8048001e243b820006150ee050048543b80800f150edff006c543b7e4003150edf300305432394003150c8dc000c5432364006150c8d3000c542818800c150a05f0030541df8800c15077df003055e66a8020c10b7ea001e542ddf8003150b75a0030542dcd8001950b712002a542db28007950b68200185428ea80289508f6a009c5414aa80349503e6a00d2540435000315010d10024540433800795010cb0036540431400195010bf00185403ca80289500bca008454021a8036150050a00ba543be87009150a0518024542814500615077d18024541df45006157998e406c15a9a390008d0126dc0125403c3903c1500bae4156540213904995004ee411455e608106c096a52040ba440cf416c88102e490dedfc012542888103c1508de2801254237890031508de04102541958a0049506562400c54144810445503ce0411454006b103655001abc00c56139000060575b4000180403c21bd80001e056e1c0006f0401521b3600015016b9400042159a100009055754000360544000001814fbc000d50534d00024094aac00009040542125a000084148240002114edf0000c093a380009c04e3d000150537b00002414d4a000090133e40000f04ca80001b0130180006c14a71000084124b4000182474700010811a940007204603000114115840005d044bf000138110740004e166424000f09989d0006c266130000f0598310003c262398000c095c490007825704c002a095bdd0006c2406c216e300003015b7100078056cec001b014ce30009c2531dc0015014c260007815302c00330101b081f890000c047d4c0006091f1d0006c1406c207b300003011eb10007824408c0012010fb70003c043d98001e010f4b00078043b100003150ea90000c540305002410396000090100c1400c080e3d000180430f00006150c2100018040305000c202f400012010bb5000845425f800031500c1409480000c040305024b400030109120006c5423dc00031500c1406c00000c041a94000f15068a0000c5419bc00031505b20000c2411b800121504380000c5410740003090402000a8540f9c00121501b00000c140654000315017a0004854057c00121597efc006c1622ed001e0d88b24006835a9a30032056a64400243408440040116ce30005015b34400241530230077054c0440108152fdb000a0d4bf24011434b691000b0d2d9b400743479d1000201008101e6fc00d81479ad003e050f48c006c343d110046050f3b400b8343cdb000c0d0f3240114342dea0007950b6f40024542da20009150b6640057540a2500303028e300030508f4c00de541e7b000195066cc003f541974001085065ac003f5414a3003015052440018541449001b1503e4c00c6540f8100139503ce400a2540a71000495028a4002d540573001515015a800395405610021d5014ac003f540522000fd50146400a25403f9000f1500f9c001e5403d50006d50361400f0c003c4402eb00589500a44001e54022e000d9500894001554021300661500804003c5401dd002895006e40036540195000795005c4006c54013b008715004a4005a5401050022950038400c05400bd001ed50026400935400870009d5001f8003f54007500301588b1e01082622c3c00b4988b0600080622c0c047017981e006c35a9478046496a51b00782401b416c878059495b21b0180256c854001415b20f000ca56c82400501003085b20300fc040dfb12fc7808b494bf1b024ba52fc0c08fe91e61b00ac247985401c491e60f0025343cc6c08b090f30f00cd043cc0c07b110dec900365437b0c002550b6550066542d93c019950b64c004e542d924028950b6460054542d90c02055036140a21e00a2342377806b5508dc9004e541e62400d950656100095419530011550654900935414478065550511b000c541440c00d9503cde0201540f36c0109503ccf0009540f32400d9503cc6008a540f30c030150289b0030540a23c0049502889004e540a20c017550145b003f540513c0025501449007b5405118018d50144300c05404a940061500f5100725403d140151500f3f00425403ce401c9500f33006654028f800f1100a230018540222c001950087300125401b3c00a95006c300185400df8013910037b00815400dbc00fd5003630099540072c01e15001bf003054006d800195001b3008454563502884029430006a80b4c1001a7000c5400648002150015300285400534003150014a0044540051c01b15000c0000cd4002f40073500087004c54001bc00d150004b001c54000fc015150002a005c540009c0291597e020028165f8070150997e014064165f8030180501b886a502402a14058216c80901a055b20040301400c400d8312fc09051094bf0040c0347980501c090f30240c0143cc050010d0f30040c03437b0100a950ca81400c540f050288090210d0a200c01e540fc50237090450d08dc0c018541e6030079506540c033541e050144090078505100c01854144010139503cc24240540f3030049503cc04078540a2090061502880c03f540a20100e55014424078540510301395014408015540510101e1501291c00c5400c5004a460060901291401e540438b00195010e14012540438300195010e0404b540f0500360901b1103f140211000a2240f02401b0906495006c140125401b0100615005104003541ec5000d890331100360406c54006c901b15001b1400354006c2000d5001b0406c5430c50006390e40d0018c402454005a5003150006c4014540009900c15000244030540008b0021500022400c5445050000810e41100008403c54000150031500003400c569c40001e0100c0c0170888b0001781403f4006c300c82004111a940000201015d000f0c04108033444bf0000d80403420b640003e0101f08036040f30001580437b00022950b6400090542880000f1500c1400f080270408dc00054041e60000f1501094003080240406540006c040d550144000138103f140030801b0403cc0009c040c95000c200a200016810439400d880078401440009c04030400a8200438000f0100f3000905406c400a82003c100288001e010151402a080030400870006c04060400d8200241000d80036010241400a8800604001b000d2042885018c40006301020d0016800e8541905000c4003c300051001505000fc00781400c40003600090501f9001b0c03c04000b4003c040024002e15066140006c0024041745000120015010681401f9001f8c00f0400024006004000840081510e1410f9001e0c0001e1df4241405009040048300006c0090901e1000012009c24053d008a4005430031a00003c015010000900805406c500d84002a300cc20000180360105d14022900180c01208000030024040000b01d15028140030c00002803c2429450408403f03108c20000095160500d900090c000014030240000301c1501f1401390000008018240ac500784002a30054200000100905024143f308c0f04e3100⟩
def w10 : NamedWitness := ⟨.typeQ,2,[4,5,7],[3,3,3,3],24234,[84,84,36,48,0,0,0,0,0,0,36,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 14 352 0 0xa3bfc003c9d1d26001e4e8e2700062746dd8003139609c0018bcaf76000c5ecb85400927658ca00493ad14200247d546100123e5cfd40062f2e48a0031392b62003cbc8171001e5e369880061f163c40030f896c10018bc4a88800c5c36b400091e1b558006130da88006c786d32003c3c36870003261b3f00090f0d9d400249804920c8ac000c78642000243c320700272618ff0006130032418fa800f0f0092418f600018f0c78c00c09863a200544c303300122617e380091309dc80018783aa4000c3c133200091e099480048f0244800307d402100123e276940062ed68840030f0ee0e004878770400124c3b81400c261dc0400d8f0edff00787876fb00243c3b7cc0151e191ca004930c8df000c98646c80244c3234c00c26180d2009130beb9000c985bfc80064c281880031e0efc40018f04c0200187811c1000c3c0434400c1e0219c0018f010cb00787807b3000c3c03d440061e01e8a0030f00f390078786cea001854322b000f2a18f60007950c7680054a85d060024542e1700122a099900031502448000ca812120012543b7e40032a191dc001950c8dc0024a8646b0006542fae400f2a17352009150b7f9003ca84e810012541d2080092a098040049504bff0024a811c100125408dfc0092a01b41e66a801e0216fd4007950b7cf0012a85b41000c5428ea8007aa021b400495010d40012a8086700185404314001aa0218400495010bf002aa8081f00065403fd80032a01f5c003d500fab0012a807b300095403d8c004aa016da00495009bd0024a8025680125400bf40092a03641e663903c0a1471c80195034a0f304080cc95b2204090885110200654054437b000006055d50001202a9980009094fbc0004809dbe0000c24e8e000060a71e800060129c40002408d4a0002406642400091330980004819831000244ae248002425704c000f02b7180009095b71000484a6718001e15302c0003023f12000909009103d980004811eb100048485e800012042ed400092b2fdf80068588bb400b02c4592003c140608353220012056ce300120ab668801c854c08c008c2a60220108152fc90005025b48800e811e7440018087a2200be143ced00010a1e648002910b6f40018a85b68000c542dab000c2a16d10006150b6640048a80a940a38c00482847a6002a541e7b0001aa0cb58003150528c0024a81e720018540a710004aa02b0800315014640030a807bc00035400bd0004ab1163c0180988b0f00084c458480200622c180190311606017016a51e00c0480e505b21e007e4ad90d8030256c85400912b6412004894bf1e01cc4a5f8d80a2252fc0c02c023cc36004091e615003048798d80aa243cc0c02c0216cbc004950b658000ca85b2a8027542d9480092a16c9e007950b64c003ca85b24802a542d9180152a16c8600d950a21e0096a846ef006354195240062a0a23c0169503cde00baa81e630003540f30c00c2a05106000d5014430030a807a700065403d1400c2a01e7e0079500f3c000ca8079c800c5403cd80032a01e6600a950caa808a40006a80331a002c40099500153003ca800a8000854005340142a00294009950014700a8a80031800c54000fc00b2af3004801856a502406c4ad9012048440b4800c084bf02409c286f6060095432a030056a19500800750a20240c6a846e1207b54144090422a0798482b95006c24024a801b12024545c4a01b10060180031c815050018c4004a8811400020424c880002a01e540cc40148488b000040080d9002410d4a000090101b2006a2001c225f80008404b6400036021e60003f0100928024202d9000060a14400002550150811b8000f010798000240832a0006604060a02880001e04054a01e60007e04048a01440003604024a00a2000ae04043800211201e6000a950152003c200288000902006500248001880087000a8080a9001e10006c000a810092802a40006c0021021445018c802a0c0018c1710080b1400168007888199400620012300a82000a2006c040036001e2204840002d00690200120004150006c00bca8169000048024c08071402d2002a300542000120168042d0a0541001b1875f200007842f02026500608010880001b01680800090033440908006080000f00a808000480185400ca01810018100000c016810172805a400000c05a0200005000d10b9281ec40000090961a000008089501b2923622b7a223880⟩
def w11 : NamedWitness := ⟨.typeQ,2,[4,5,12],[3,3,3,3],71724,[288,288,12,288,0,0,0,0,0,0,24,0,0,0,0,0,0,0],unpack 16 559 0 0x154980096043b83801684877040003090ee050003121dc0400ba243b7fc01684876fe0001890edf6005a121dbe600ae24388b0000c4864770007890c8e8000c12191ca00ba2432388001848646f802b890c8dc001512191b200cc2432358003c4864698030090c069003d9217d72007b242e6a40078485cd1800c090b7f9001e1216fe600302413044006c4825ff801e0904bf30018120472200362408dfc00f04811b9803309799aa006c22d4d54008d456cea801208a60550011510a3aa0018c2032ac052aa0009c201e5400d84402f2801208804350024110050a0024234400380121669a0700842877d12016890efa20003121df43007e243be8501144877d0401b090efa0402d121ba24805a243744700fc486e88a01b090dd10c036121ba20805a24229890024481cb1201f890a38e40354a146d3801214048180a51c80ac9403c3902708805d72035510084e40b422009dc807245e608102708b5290204b115b220406f2297e4080724437b8100b4a86f6fc01f890dedf404e121bdbd006c2437b7900b44846f0201b950512040962a079c080d224006b106908cb4e00009c5918c000480b1e080001695b870000182aa6600006614fbc0001ec29558000ac94edf00019809d1c000168138f40004c926f600004e14d9b00010829a9400013850147219f200004812c4c0003e123a38000c6146a500013e280dc206030000d008ac20002d69984c000030b30620000625eaa4000308ae2480006095c130000922b74e0001e156e30000180adb880003015b3b0002a0a3d980000c047ac400018087db8001e050ec400003021d52000060439600012c4871e8003609006f4067c80002a50bd00004812176a000a5242e680000c484a40000189092d0002412122400069241fa40008428360000228906a500066120cde0002724100800162481f3800018100184016c800024501950000d9202f40000604057c0000c4c463400121188b6c0024231169000484622c9001268bccc600240d6a6440013a2b67180090356cd10004e8a6022002dd14bf240048223cdf80003443d2300006887a220024110f3b40001a21e6d80003443cc9001208865be0004210caec00564a16f980048142dbd00180285b56002a010024605b44004d010b66400d10a1471800905404228144d8000c0409f1800a2408f4c0024c211bc80038341e7b001202832d60029810120a012d9014a3002040828b60004850512400220a04814044d201f26000c6103e0400390a079c8016a340a3b0019c280ac2002981014ac00411a028c8016a54042f000908807f200139100f9c0025a201ea80099440242801e1801684402eb003248805b20007910240a0162400213000b40804140000d100804000f2200f30000c54019e000a28800c50017a001500802ac001511004ec0111220094800b14400e10012c88019e0000d1002f4004822004c8000944007e000068800ea00259188b1e001e231161e0034c622c24007e8c458300109188b030046a2f304200304409020f303c005435a947803548ad910800c115b21e00eea2b6436006f456c854002a8ad9048009715b203005c6297e3c0267452fc6c01838a5f818042d11e6210021223cc2a00db447983c00e188f304801f910f321003e621e636010cc43cc3c0162887984801cf10f3030083621bd98009024021281bd920054242d93c012c485b248028890b646004e1216c860179240271811bbc00d22423724012ca83cc4801989000c6007e201953001380832a4806d8906543006882018d4015640288f0004810511b00212a0a2060041540bae8079bc0046b40f36c01a4481e6480030903cc6004812079860167240a26c00fc4814418032c90145b00421202892000c0405118000c480a218059c900f5100602a01e8a00ba5403cfc0180480f65003ce400b44807998055890078a006cf00361100a3e007ca201476003f440288c007e880445800fd100873001fa200dc200845401e2800dbc00d84401b6c007e880367801091006c3001fa200a62008424014ac007e88028f80109100513003f2a01b1400381000622006fc00fc4400dec033ca801b78010910174a001b1801c91001d100421200396019e24006fc00848809c40006cc00cc4836c50336e000354036c340069c010c8800c780181100162003f2200294005e440051c0188880067800f11000b7000222000ba002a44000fc01fc880013803c91001884bf0160108597e0200450a0079097e01c0660b2fc02805a165f80300548bcc0160030d027083cc01204e0d02888013831a940901802b52802008b103fc82d901202d0d5b200c003e2b6400803ac41052097e048174352fc01014d88f3016012d11e601c030223cc02804b443cc0b00938879812029b10f3014024e21e6018040c43cc01014d886f608009090dec0c0091200d880ca82c0180a195048054240061819503801214006280078c0018406540a00c050ca8040392a0078c0a20240150a144018030542370901a46846e060090907980c018120ca82001e341950301204807250054100a20480c614144030048482880202a0903cc280091a049940084601e61203c0903cc0c00c1207981002a340631807980805a140a2090168a814406019950288040691202884812024051030060a80a20204809010e2c01e2a00314010e2405412021c3804e24043850078480a85004383001848087020288900d82408d2200a9400a2240cf2200314006c2c0062204e140150800361203309006c14015e200d808018440062000a25800c24014450024881445000d8903188801b0a006710036040482200365801b44006c901208800d8a006d1001b04048220cbb00a686000c72330050018c4038220079000169c0120a0016880204400127001c88001320221100024c006220004880884400083003ca8534500008102c488000fe006910001f400a220003d805a5400079006c8800076003110000d40062200017800c44000290018880004201c91000064027220000a804e440000d009c880844004e194e200001e14055a11160000783406320d4a0000301407be00420c4bf00003d8a5b200001e04060201e600005434064a800b4c0b640001e1214400000c54003280228801202046e00004810798000062a02a080654000450a02e34051000084d205b9400846012c200f300001828088500a200027448168500139803d08008e200a2000078101290004b2a02290010e00009020271400f300025a202410000c40006100288000840803050021c00108880ed4000608006c00018040872800360005d4404e28147100abc6000c6085e61000ca00a0c000618002d0003484078280331002c46000a2003f05014c80005a00438d0138a00a83000608000d8005404006280009000bc44051280401002406009c100009001bc080010805a150f48a0246400fc188aea80001e06f6020a094009c80000d805e8900012003322002540000f0090220001200db540c628022900120400003001b010642a00001806c0900f0a00001601091024ca002a400000a013848606500b72000004835a340362000002803334000040012a80000604755021ca0042400000200f0481cb5000c2000d8c00000409c1206794006c638c5a22d04845f00⟩
def w12 : NamedWitness := ⟨.typeQ,2,[4,5,13],[3,3,3,3],16356,[60,60,12,36,0,0,0,0,0,0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 13 321 0 0xa3bfc00613a3a4c00613a389c00493a36ec004939609c0031795eec00313959dc001979582c00197b2e1500613b2c6500613b2ab500493b290500493973f500317972450031796d350019796b85001938eea50018f8da65001978da5f003178c625001978b1e5001978b1df0030f76ddc0031369ffc0030f5acfc0018f587dc0018f3a1dc003132d3fc0030f1e0fc0018f1bbdc001930bea1006130bcf1006130bb41004930b9910049389da5001970ee0e0048f0ee020060f0edf60018f0edf30030f0c8e8006130c8e500f130c8e20031300c483237c0183c3236404e4c3234c0424c2e6a400c4c2dfcc00c4c2740800c3c1d2080063c1304401e3c1303800c3c1300801e3c12ffc01e3c12fd800c3c08e4401e3c08e3800c3c08e0801e3c08dd800c3d2ab000064c2dbd00244c2db400024c03d140243c03cfc0063c03ce40303c37b0700b4e09d3000c1431ec00060431e3000c0609778009043b7fc012243b7d800c24323b801e243237c00c243237002a243235801e24301a4024242fae4024242e6a4018242e68c00c242dfe4024242744400c241d24400c241d2080062412fcc00c2408dfc01e2408dcc00c25e66a801b456cea800c4400d40a3aa00a8108f6a003010103e000d100ff60019100fae0019100f66000d17998e409115b38e405510a38e40b457982040b515b22040491001a24630000a95ccb00006055d50001824024454cc0007814fbc0002454aac00030938f400060133e40000c11a94000605a77c000189a761000185984c00018598310001815b8c0003015b710003011ecc0003011eb1000301091200018197efc000d188c680025188b6c0031188b48003d188b24008517998c0061100641a9a3000c056ce3000f456cd1000f456cbf0009456c9b000f45302300064530110036452fc9001e4479bf0009443d11003c443cc9001e442dcf0001042db4000a042dab0044542da2001e142d99004e04054408f4c00101065ac00a8503e4c0050503ce400181015840030100fe40025100f540055100f0c009d10084c00a910079800181005e800181a7115001f188b1e0085188b0f0025188b0c0019188b090061188b06006d188b0300b517981e00d916a51e015d15b21e017515b21b003d15b215002515b209002514bf1e01f914bf1b00d914bf03008511e615005b11e609002b10f31b00cd10f303008510b65e003090b64f006010b64c003010b649009010b64600a810b6430108108dde0030906549006010511e0060903cde0078903cc3007950288300181014430078100c5004a6400c2403d380122403d1400c2403cfc0302403cf000c54019400f390048900f36004890245003ccc02a2403140037b003090036300311001cb00615001b3006090905051d001e30006a80ae040058801a440054c00c44005340184400528018440051c038440033c022440018c00844000fc036440009c01445e60090484415106a502401895b202418114bf02423510dec0c05890ca804080908dc2405c900f5014409021240f3090522401b090094400d8900944391418f40006390543452940002042d11000054049101e400c0888b000060502a41a9400012040e50006212fc0004e04b640002a0404900f300019810b64000d8901320018408dc0007410654000d810125009080510000481018500b0803cc000e8102880012010144001f810129000601010e00055101e5003cc001824079000a200048101240021c00180400d8003044006c0027442e9412640150c0018c1be410016800a11024500790024100051010804002d00644409140006c001910004800e9103050181000c30000900540400084009545b9407e40060c0001e1ac4903c500310024200006c08a0400048012440c100000f00481000090061501b500001803c440d94036400000c048040090006300000a00c2463140b4402b8c0000252305000008011100c5000001018440f14012331bc8a59128080⟩
def w13 : NamedWitness := ⟨.typeQ,2,[4,5,14],[3,3,3,3],358,[2,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 8 464 0 0xee0e00921dc0401243b7fc024876fb00490edf30092f335401340a81475401340a8010d4014688005022cfbc0a0459a681c04a1df4481243be86024877d0a0490efa080921df4081265f927012bccc7204d0a38e409a146d2809414a39026804272051004ee40ab4e24000a5e6081048b529020d15b22040a21bdc0815437b7e02486f6fa0490dede80921bdbc81242378102a82890209503ce041aa114001ac42232318001152ab000209dbe000493a380009271e800114dec000229b360004135280008a67c800124b13000108090747000108d4a00049180c001122b0800105704c0024ad9d800490e58000921c7a001242f40002485da800490912000920d80001141a94002082010004988bb4009af331801b56ce30036a6022008d4bf24011a5b36802343d110066879fe004d0f3b4019a1e648023432bb002285b7a00210b688006a16cc80114068147180084289b002283cf60045065ac010a0a51801540f3900428147600a5028a4004a02b080104052b002680a32008d00f5400aa01e1800840396001a80654002103a0042600450080400aa00f30009401dd002a8037200250067800aa034005e8008a00ab000d4013b004a80252009503a001c20041002f400ea004c800d40075005ac458180510483cc0f004d0280131a947804482416c878064ad90d80495b20300e208c4bf1e031297e3603452fc0c0788f31080491e61500921e63602a43cc3c03487984802d0f30301521bd98012437b2402485b2480350b646005216c8602a428878016825023778016846e480490798900920ca9800a419524034832a1802104a0288f002d0511b006a0a20601540f37807a81e6d806903cc6011209403cc3009a0513602240a22402a82d00a20c01080a2d80550144301aa01ea2015403d140248079f804900f39011201e660224036780288051f005100a3b00aa0144601240222c02a804398049006de00a200db6012401b3c02a8036180490052b00aa00a3e01240144c02a801bf00510037b0192006de01540a0006c602240072c064800df8049001b301aa1d4148000d5018d00162006a0029a00c400528038800a380b1000bd005a0016e00d4001440288002580350003f01aa0005a0144000a802880013811597e02c10b2fc0401140912fc0381165f805024cbf0060450483cc01204d0280231a94090428131a940102483416c809046ad900208d06803312fc0902481c12fc010548f30160490180f300e0291e601408a06c0f30241520300f30140ca1e60182240601e60083a432a0902486540a0550ca8040aa1440481b42880302a815009811b8480a42370302483cc0604906540c09205402601a01440902282880605505100805a07405100404a07985015412804c03401e61204503cc0c0920798101a40980798082240a20a01282500a20901281440607502880804a0510082d40510a02480a2120c901440c09202c01440804a0288083540438b02a808712089010e1c0aa021c281540a8021c181240a8021c081240a801b0480c41200144481a402881024804392049008704092094006c240d200d82815401b010248028920550051140aa00a208154128050003624152006c28144128006c081441680036480a4006c50248150006c104483501e00031c85b4005a9028800b5002d026000b4e04500169806a03000169409a03000168c05a002d08134002d90588005a609101a0005a208d0006e416a000da80b4001b30188003620ad0004a412a0009380d40012502a80024606d00048411a0004d00d40e80004c82340009501680c00009302680012403501a0001220cd00020c06a1940480001024890001fc0920003e81240007b02a8000f20950001440620002480d40004501880007a0310000e406a0001a80c40003101880005a0350000a406a0001280d40002104a80003a05500006c06a0000d00c40001904a80002a0b50000440ea0000781440000e02a80001a0b502844580008d028352800089028023011097e0001140a01e60002342d90004a81202370002281a01950001282501440002483500f30004481d00a20003483500900288001140a0021c001240a801e6001440a00144001a40a0010e00124120006c001a40a8050001b000920b40a808b1b08003181b040a8002d0014422805000144019a0900460005a004508a00036004d02a0002400b10aa0240000900568c5026004c0001e10021140180000d81090001200a20540180000780c902a00004804902a02400001808484d00000c0a482500000a06486501600000482b40000508480000804902a0000060c902a00c01900000101141a80c800000410a0d40167421d082c0⟩
def w14 : NamedWitness := ⟨.typeQ,2,[4,5,15],[3,3,3,3],3978,[26,26,4,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 441 0 0x1981b8051414a390042bcc10206910198352902008901682d910200890dedfc00d2005408de0401120a240805540f38101ca81a50006b10348a7de0002494d3400011276f8000e24e8e0000e49c7a00020537b00001926a50000304cf90001c294e200018924b400070a3528000f146030002628ac20005c112fc00011220e8000216613000042cc188000895c13000212b7180004256dc400080ad9d8000c14ce300018298160006047b30000848f588001090bd0000202176a00040425200004484968000890084048900008106c00001020d4a000204020808040004065fbf004a2c45da0044188b2400da2d4c88002156cd1003c2ad912006054c0440208a07e44bf24017425b3680030479bf004628f35a003450f444019821e7f8008043ced005028799200e05006206576000810b6d00098a03440b6ac0080216d10005042d9900280851360028508e500010211c5800c142379001c283cf600281065d00178a0cb58039141959001e0828920014103ce40180a051d801f1405610028a80a560098501488002aa028c80305403960004a8065400081007980030a00ee800704017a000c080252003550038400a82003a80150622c3c01c4c45830004188b0300792f303c01a45a947805c480d416c8780524ad90d803d15b21500282b6412007856c80c0454a5f8f017c94bf1b00e1297e06033a40f103cc2a00b047983c04848f304805c90f31b017d21e61e030c43cc2402948798180cf10b6490069216c8c007242d90c0424846ef0034908dcc0011211b9200f241953001c4832a4806c9065430061203540511e007920a236005241440c01aa81e6f00ad503cdb0091207992004240f318020a81e6180a550289b005120511200304041005106013040516c012480a2480109014460012a028860292403d14016a8079f8025500f3900b2a01e6601454028f800488051d801d500a23003a20111600754021cc00ea8036d801c9006cf004a200d8600724014ac00e48028f8025500513003aa006fc0042400dec042a801b78025500363010920039602154006fc012a800d98085504ea04e401a180035408a0400588001a800a9801710014d006aa00294006d40051c079a8006780551000b701622000de001540018c01fa8002580935000420056a0007e034d4000cc002a80015000d100027029ab2fc0380b15e6009034881441a94090404b52802058503082d901207095b200c010ab6400816440d2097e04836252fc03004282aa12fc0100b296c80a01091e601c089201081e6014068a3cc01802243cc09060480f403cc05016487980606090f300418121950480ca432a07007286540c00e9019406540a00850ca80c00ea195010019432a01019a85101202050a200c0492019408dc24079211b81809241e6030124832a08018901aa032a06008505102800d2069402a4028812008505100c04920a20081a540f30a01d481c500f309040481e606024903cc080692079808272402900510481314049005101804140a201030a80a21403d5014424139202c801440c020a0288100f240510104e48087120609010e1c0592021c2809240438302c48087020509004a005112069100a2040392010e480724021c100e48036120695006c14049200d80807240144900e480288a0249005104039205940036241112006c28092400d810424800d920849001b14049200360821241a280d100018e41a1a002d4817d406a801d000169c098a035400d800630005a50102800b4606b5009a000b4204d100ca0005b20451000b440baa000dc81754001b102e8800252093500049406e20009180dd400121049880013400b501aa0001320b5100025404aa0004980fd400092005883750000910068852500008102c88000fe0175008a0000fa00310001ec05aa0003c80c5400051007880009200f500011401e20001e803c400039007a80006a01350000c401e200016803d400029009a80004a00f1000084096a0000e806d400019025a80002a04b5005a0000220111015a00001a021101c801c2222c00006280a401390d4a00007156c80001a481840159007044bf00001025b20000a24052009880f3000018a03540b64000792144000042423700040483cc0001050344032a00018505240021014400004081d50141007980004140da8051000122412280588014400078a02d001a40087000101030a007980010901a801120010801440002040628010e00162407a006080082001b00010102ea00740006c002248275025200d0c0018c0bf020954001680012213140308014300051002c28006c000c502ca02d4003980016801a14001b007ca823500012004e885450162001cc000240188a23d406c80043136100003c0bc0419a802500001b01892000240202406200001e03c2400024029a8245007200000c0242423680000602f2406a801700000281a1211d4036800001204cd00c800000a0989004a00000801c9026a0000060649026a004401390000010041414a801900564000002010505ca3932220881280⟩
def w15 : NamedWitness := ⟨.typeQ,2,[4,6,6],[3,3,3,3],17280,[60,72,42,60,0,0,0,0,0,0,12,0,0,0,0,0,0,0],unpack 14 419 0 0x3d4dc000615ea4a00030ab8218006053ddb8000c29ee940006147d0400030a3e4c0001810dad00018a86d5600155436a2000c2a1b4c8008550d9f80006a86cea000c54322b00062a19038001950c7b0000ca863c6000c5427de0004aa13ea8000d5076f80012a83b6a000355eaa8800312f552c0018979ed2000c4adfcf001e256fe3000312b7bb8001a13dea2000c49ef4b000624f4b48003121dc10003150ee05002aa877010018543b7fc010aa1dbec000d50edf30018a86477000c54323940032a191b8001950c8d90018a850310009542817c001aa0efc400255077df0006abccd5004835a9aa80079ab67540054d00bca0030a80285002dd47c7490134a3dce4804a50a0518006a84f50c003541df46001aa0ec43000d57998e409c6b53472025b56ce390319a023bb00075011958003a80427200f54013b900daaf30408138d6a520404b6ad91020543404a9a000ea0254100075006e0401ea801c0200355bd80000542aea80000c14fbc0000c6a69a0000634e3d0000902654000054130180002a08d4a00018144bf000031a20e800018d8952000120c48e0000316239800120af4e60002455c49000604ae17000301402442e0980030156fe000030a009216f74000d8a018216e30000f0a018216dc4000f02b6ac0003c15b3b000484a6718002a15324800060a98ee0003014c5c0000c2a6130003c15302c0018023f12000c091f6e0006028fa980039147ce000030a01ea07c740002ca01e207b30000c0a3d62000d851e960001e48f3d8001524408c0018021f6e0006c10f6600060087a580030043960000f121c7a0007950d140003c2867c8001e5430f00003ea18420001950bd00004b085da800240425200004aa0035024b400030a0d800004e106a500012a83450000ad410080007aa07ce0003d5017a0001ea80af8000f562323000a1b117680020d88b2400346bccc6004235a9a300225ad4c880062d6a524000768180c5b38c00180ad9a2001bb5302300419a980880110d4bf6c00086a5f920036b4b691000c1a3ce880040d1e6b4001d687a460015b43d1100215a1e7680038d0f36c00066879920032342dbd0007aa16d10000d50b6640024a8513600035423d30000ea0f3d8000d503e040009681e72000c54056100026a028c80031500fe4000fa807ce0004d403d50001aa019500028500bac00902805220001d4022e0003ea01128001350084c005aa8040200155401dd0010aa00ca800315005c4001ba809d4004ec00962802520022d40105000fea0070800bb5002f40054a80132001cd4007e00026a003a800bb588b1e00116c4587800bb622c0c00c9af303c0108d6a51e00926b528d800d35a940c0015a03ab16c87802b82b64360040d0425897e3c003c94bf1b007c6a5f848006352fc0c01d9a5b2360024d1e60f003648798f0014b43cc6c01b9a1e61e0046d0f30900066879818031342d93c001aa16c8c000d50b6430021a81e6d8004d40f30c0055a028b60012d014430015a807a7000ad403cfc00b6a01e720013500f33001ba806c9000324001a005f1000c04028f8012ea0144600315008730009a8036f002d5401b6c00fea00da4000c1006cf004ba80361800ad4014ac00d2a00a44001550051f0040a80ef40037e00504801bd802d5400dbc0122a006c600e55001cb0069a800df802bd4006d8003ea0036600e550c328003540150d00147001aa8001f800d540009c0061af3004812cd7980140016b52812071b406962d9012069256c8010079a97e04828ad4bf00403d68f300e017247980500d8a1e6048078d0f3014003687980201e3437b010032a19500801950a200c006a83cc06003540f30900e6a0252300489012914018a80870c01214043850062a016d003040051120181401b0900f2a00d8280195006c0400ca812d40036240604801b0201e54006c900f2a00360807950c3280031c8288d0018c400868619400020414468000f2002369c400015032fc0000a810151803a2222c000118a01e3000a4003846a500005e08084c01890038112fc0002a025b20001a410031802b20052207980008a0437b00012ea1950000975013a816c800006d004a81440000481000e8015200182046e0005104006a03cc0000f34015600608065400090080c140091000c101440000a8203c5003040048403cc00084080974028800090080f140079000c10051000288200950036400798003014066400d8400a20005a08078801e08010e000f01015100301000d8002d0200f50018400844001b000d2085294003200b4300063035e82002d00111503c28002880048d000fc001468006c001504012a009cc006080016801201000900064a800360077540c2a00244000480060081f940109800910000900228200042011150a52800c40168617e880001e0d7a081e140001b002468000a800a340004800a920145000c80048c012100001e012010000c0064a81c1400009000e681614001a000920000180240207e5004260024800003008a0800016015540000a00aaa17d5009080000120a534002a00000a00c3400003009aa0215000c80000040182407ea0030c00610000008018500aa8bf1223e2216d40⟩
def w16 : NamedWitness := ⟨.typeQ,2,[4,6,7],[3,3,3,3],5700,[24,24,24,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 491 0 0xf150000c15e23400180a36280030146aa00060b04e9800615eaa880184bd54b003095bf9e006127bd4400c24f7a5801848f9cf001811f1ee00902018c799aa00602147540065423da800ca829550019503e6a0032a01e5400654021a800ca8f9c1203051f1d24060af331c8181428e39018a847a7203150528e4032a07c9c80654046e900ca807872031500bae4092a0109c80c54013b900cabcc102060900da040c2a014808185401b8103ca801c020615876c00030309c8000625fa40000c4b7b00006096e1c000612d9b0001225ae5000180abaa000181510000030a9f78001e2534d0003c4815212ab000062a4b4000301482400061276f8001824e8e0001829c7a00030532a0000c0262b8000c04c06000300976a0003052b0800030253880006046f60001848d4a00030112fc000c1220e800182624dc00184c47300030588cb00060a03085c4900060ab85c001815704c00304adee80030101842dc600030501842db88003015b56000602b676001515338c00182a6490003094c7700061298b8000c25309800482a60580084501840fc48003051f6e000c0a3ea6000c247c740018280c207b30001828f588006091e960006023cf6000c14408c0012287e90002490fb7000a921f380009043e040012087b30008490f4b0010921b00000c1435940018280c2034500018280c2033e400182861e0003010c2100060217a00018042ed40030084a4000315092d00062a1224000c1423dc0018a836000030906a500062a0d14000c5419bc0018a8237000315045300062a0870000c041074001828201000615018401f380030501e600062a0396000c5406c00018280ca800315017a000c2a02be00185622ed00280c45920090d7998c00602d4c8800c35a94900506ad9c6009055b3440180ab64d80101412d8b644800e95302300302a602200f054bf6c0080297e4807014b66d0010296c920030d1e76800c0a3ce8802c1479bf005028f35a00a011e66c00c0a3cc480201415181e888022143ced00782879b600b05027607992017250cb7c0062a195d800c5432a9000ca85b9e003150b6ac0062a16cc800654062814718006340f2811e9800634238b0018a832d6003150528c001aa0a248006540f93001ea81e960031503d080062a079c8018540a29000ca80a5600315014880062a028c80185403d50012a8071a0019500ad40032a014d00065402910024a804a400195009240032a011700185402250036a80402001950077400c2a00dc8012540171000ca8029a00255004ec0060a009480065401050030a801d400195003840122a005e8009540099001ea8010e00255001f8007aa003a80245622c3c0084c45818010d6a51e00c12d4a0600c256c8780304ad904801094bf1e0241297e36024252fc240504a5f8180f092d91b0021a5b21e00824b640c01068f30d802091e615012123cc1e024247982401048798f006090f31b010121e61e018243cc2404068798180c0d0b6430032a1443c012542882400ca846ef0061508dc90032a0f312006541952400ca8288f00615051090032a0a206006540f37803ca81e648019503cc30062a05112006540a20c00ca80a2f00195014490032a0288600c5404a8801848094f800d500f3f004aa01b3c01854036480184805f100309048a0051f0030900a230032a010ec00354021cc006a8036f00a95006db0062a00da400c0401b3c024a80361801950052b0062a00a4400c540147c02aa80289801950037e01b2a006f600c5400dbc024a801b4801950036300c2a0039600c54006fc02aa800dc80195001b60032a00366018544b2806100486000d5003010019e0022a0033600c540051c010a80043801150006f0042a000cc004540018c008a8002580415000420082a0007e01854000cc010a80016805150002a00a2a0004e02855a94090484b52802010d5b20240c12b6400804352fc090904a5f80207092d9014021a02081e601c060a3cc02814147980300828f300201090f30240e121e602808243cc030084879802070902aa051012030d036a046e12030d05102416aa07984833540f30100ca80a2120195014404032a025228095404385012a806c120615030a018200288901828051020315008724032a010e100354021c1006a8036120915006c14062a00d8080c5401445012a801b120f15003614062a006c081854006c9030a800d8a0555001b08062a0036081854422809100018e41e1a0031a80c54005a5010a80048201150006e4022a000d900454001b1010a8002520315000484062a0004c8105400092008a80012204150c0a000102180d0001f4022a0003c8045400025008a8000320115000054042a000068085404112fc00010041a11116000141406180908030235280003015b20000c12030c0784024112fc000300814200a085b200014041a1006040f30001002019401840654000301018a05b200030900ca0510000301048400c1023700018083cc00060900ca0182006080ca8000c040c280304051000060206140304018100f300018081250061003040288000602061403040181005100018080c5003cc001828182012080144000c04061007840087000f0209080302001b000601012a01e200608003600180430280d900606000c60a085001680062a0b140186000a200905000fc006020f04000d800c02090c06020005a00c010009000c2a081403020003600901050a03c1000120060083c5009180c040002401802121406080000f01b0d050a00c300006c01848000a806090001200602031400c6024200003c01808000600615058a000048030d000060182a0c140186030200000c01808000140415090a05a4030189908000024f60a018c018400000a030500000c082a0514000008060a051403060000020305030a46820c6097280⟩
def w17 : NamedWitness := ⟨.typeQ,2,[4,6,12],[3,3,3,3],189996,[576,576,336,576,0,0,0,0,0,0,156,0,0,0,0,0,0,0],unpack 17 512 0 0x3690000540431ec000d6842a930014d043b820004e243b80801b0243b7fc0108243b7d80108243b7cc006024323b801a424323a0009c243239401b0243237c006024323700114243236401a4243234c005424301f8008424301a40084242fb380084242fae4009c242e6f80084242e6a40084242e0380084242dfe4008425e66a8012035a9aa80090356cea800903428ea800903414aa8006f340241400f2a0048110086a0042150efa2400a890efa1800a890efa1400a890efa10013890efa0800a890efa0400a890dd12000a890dd11c00a8909ea1800a8907621800a890a38e409c0d08f4e405acd0528e409c6d00f0e401b110084e4033d17982040b70d6a52040570d5b220406e4d012afc00a89006e0403315001ac42c70d84e400021056f6000015094fbc000600d4aac00015053a380000c0d38f4000468532a00003605301800036051a94000300d88e60002a057a73000138501021170b80004e04009085c130007c855bdd00048050102116e300004e056dc400150056cec0005895338c00144153248000300531dc00030053170000300530980018015302c00088947db8001501402c481f5300045c51f1d00048090102107b300004e047ac4001501479ec0005894408c000f6143edc00030043d9800088943d2c00088943b10000a8243aa4000a82405e880e5800013810e3d000810900062036000002a0435940003024040880d140001381013e2033e40004e04012080c3c0000d810c210001f810100a0021040bd000006610078202ed400162042e6800024042dfc0006c0425f800030142520000a82424b4000e4242448000d80423dc00078041fa40003c141b00000f0241a94000e4241a28000780419bc000782416c8000302401208046e00033010043a010e0000288410740006c240024804020006cc103e7000480101b00001e0901950001b01017a0004809015f000480188c8c0051cd00d232231a000421622ed0007b3622e4000903622db000f33622d2000f33622c90015634048107998c006c0d6a68c006c0d6a64400300d5b38c00900d5b34400300d4c08c00720d4c04400780d4bf2400330d2da44001e0d0f444006c0d0f3b400060d0f32400330d0caa40016ed0b7cc00372d0b73c00096d0b6f400366d0b6ac003ead0b688003ead014d502d9900151b428e30027c34289b000480423d300432341e7b0004814196b000acb404814024f30061840528c0090c10516c00240d05124002a0d0360500bd0c01c8100f9300120040f8100061b40f390021c3401b0c028ec0042c5015840058ed014ac00462d0146400870d014410046e0004e04042f002224403f9002d41403e7000c60402a1400f5400ba010018500240400bac001c8101b0500213001380401e60011a1401dd000b24400214005e80048050055800038500b44006604004ec005101004a400ba05004140080850038400e1110033c002705002f400b70100264007d91001d400e10588b1e00204d88b0f00150d88b09001b0d88b030033cd01b041e607802403406f106a51e00900d6a51b0021cd027c416c87802fa356c86c0087352fc780474352fc6c01ce352fc240084352fc0c017434f3084003c34b646c00ba347988400903479854001e343cc840024343cc780090343cc6c0225343cc3c0078343cc2400a8343cc0c0174342d9840156242d9780036242d9480090542d93c0156542d9240066542d9180156542d90c024c541e62400182419530000c3419524001834144780090541446c0024341440c003c340f3780030540481403cdb00090d03cc300330d0289b00090d02883000f0d0024300516c0120240510c00cc3403d3800b45403d14005a5403ce401205403ccc016e540367801204402f880070240211400e440028f801f824021d800782401b8401985409014006de009009006db007b15006cf003c09006c3001195005310066150052b006a950051f001e0901625007f900037e00f6090037b00ac890036f001e150036300cb95001cb00ad95001bf001195001b6001189001b300cb9506f05017410001aa03d80d001a700758d00162005b8d0014d00280d0014700388d000f300010d000cf007e0d00063004d8d0003f00b28d0002d001c0d00027003e0d02dc41e600902dc340a0906a50241134d032a400ca8c5b202402e855b20040270d4bf0241cc8d4bf0040348d1e601c009051e6014006cd0f30240348d0f301400ead0f30040348d0dec1000e490dec0c019890ca80c006090ca80403cc90a202406fcd0a200c0138908dc240cccd07980c01389028e5006f6c05102406d890510040012d058e500f30901ec340f3010046b40a2030087340a2010064b4051090046b4051010046b40438b00ae540438601382408d14010e1400b09004e500438200182404381007e240409000d82401505014a400888800a22404805016b5001b09022b2401b0500ea440144500da5406e5402554000d8904502400d81010844006c9010844006c5002614006c101085436f100018e42520d0018c400f0d0002640710d0e945016b0c000204b07090001f40180d0001e401a0d00009400b0d00005400b0d00003400b0d0168329c4000288065f8000150040708c01c82222c00005a1401210012030003046a5000087010120400660c00302001e044bf0000f0012d90000d2010048400282c0f3000171c100f050057c80ca8000264100d8502d900025e24048140a200000c0901d42023700026404013940069201e6000099040120c0108201950002a00405d1401d7200240405100005f4102405000f0c02b82000c0403cc000a801012050066080288000a8010198500120c027f2000c040144000da4101290007201004e500810800f3000390501204001c8801c81002880022e04059880087000de8100a840090040036000f001015c2002a04001b000ff0105d0503c610052830006304da01409c1400168001e0d02d05000b5000e4300ee8400144015301000fc00080d0231400390c022810002d001f20409014000e30001b003960402a1400c3400420400048007c8102705008c5000d83000090073e0405114000210006110cf05000c100001e01b00d04f2500108c0001b01248900015001c0d0018400004800780400c100078300a2080000f00f0010000c00ba150558500138800009008e810390500b4080000600a80105a0500118c0438200000c03ae040000b002a340000a00cf544789409f0401f20c388e20000095cbe14000050010340000300a85402114010e4000002006c240c6d4004e400000100363405a1400a831f6e0826a01372180⟩
def w18 : NamedWitness := ⟨.typeQ,2,[4,6,13],[3,3,3,3],2400,[12,12,4,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 11 557 0 0xf79b000450b46c00204323b800890c8e5004243236400890190018c799aa0060428ea8008d052aa0063403ca8011100540086a004043744701090dd10c022427a8b010909ea18042427a85010907622c04241d886010907621404241368b008904da18022413685008902522c02240948600890252140225e663901916a68e408c4065014a39030d00f0e406469c41f01097982040c35a948101095b2204082404abf0109012aec0224029010295006e04085400e0102150514001ac41a35ae50000294fbc00070534d0000894aac000624edf00010938f40004a4cf900014529c400040492d0001a91a940004846030001a915840007244bf0000891074000226a07800105a7e800021404129f34000610088a77c0002169d8400181893700022570b8001055c130006156f74000e15ba70001156e30001055b710006256cec001854ce30001253098000c14c0b0005047db8001051f1d0003a47b30001051eb10006243edc001090f660004143d2c001050e3d0002243450001090cf900062404202f40000850bb5000824252000089092d000424244800189008408f70002041fa40008906c00006041a9400209068a000224022019bc00081046e000214082010080008103e70006240a8c0008901b0000424065400109017a000614057c0018988bb400384021222c90040101907998c003340131a9a3001055b38c003456cda000915b34400e156cbf001815b26c00cc56c89004114c08c00515301100545040c4bf2400b0479bf002251e6b4001943d11004910f3b40099401403cc9006410caec004142dbd001010b6d0005540c502dab000450b688005942d99002550a38c00334289b00095030c08f4c00414238b0010d08de4003341e7b00081008c065d000904196b004c10656400334093014a300101051240010405500f930038d03d08004840f39005cd028ec00c04056100185014ac00f340522001650146401754046e0018500fe400c0403d500485019000f0c0061403960008500ca8002040291003050089400c14015002400213002c5007980061401dd00301007080021401b900305005e800614015600085004a400e1401050041502d0003840111400bd003850026401014007e00115001d401c5622c24002d88b03000b40741e6078030d01d0030c6a51e00625a940c002d039003cc5b21e002240d412fc78060d4bf1b00c252fc24020d4bf0300eb4b646c00e92d90f007a479878008100901e61500c247983c030d0f31e006a43cc6c04090f30f00a243cc24022d0f30300eb42d93c00890b646002542d90c03090a21e0025428824019508dde004542372401890799e002541e62401890655e00254025019524010d0511e004541446c019505109006241440c030903cde006540f36c030903cc9006540f318009503cc3012240a27800950289b006340a22401950288300c540517802090145b00c2405124018901446002240510c048900f330022403684009500d9e0064402fc400890154019000a3e007240288c0091008760025401b84009503140288006de0020401b6c0289006cf00b2401b0c01890053100224014ac02090051f009240144c0089019401100037e01e2400dec03890036f0070400d8c0515001cb01024006fc0249001b600454006cc05150f940b100b0c001aa076040058801ad0014d0014402400051c02ed000cf00eb4002dc02ed0007b000b40018c01f50004b006b40010803ed05100003f006b4000cc024d0002d008340009c082d0190798024023403c00431a940903290310010c5b202404140c400c312fc0902894bf0040c24b6405008d00901e601c06147980502050f30240c243cc05008d0f30040c4432a0901950ca814035432a0200890ca8040c242880a008901940a20240c3428803010908dc28022408d0083023709020908dc0c04542370100ad07982802241e6030109065428025419503010905102802240c50063014409050905100c04241440103a903cc28022414500a300f309038903cc0c04240f302015503cc0414a40a20a014902882409240a20301c90288040f240510a012901442414a40510301b501440804a40510105290094010e1c022404385008900d8240a5408500640022002889020500a2040444145001b090089006c14022401b01011500511402241450084000d890289003614022400d810409001b241054006c50195001b080444006c1041506940a900018e412340063100b10250000b640134002d103510006c40134001290231000494065400121029500026804c411c00009900cd00025407b400093013500d400024411c4285000081040d0001f404540007a00550001e4075400063005500015c01540004b00550000fc02340003900d50000cc01540003100d50000b40654000270055000098015400025019500008403540001b0055000064035400015029500004401340000f0155000038053402500000d020d009097e000022406c0063222c0002e9013000ec02086a500006140b400a300d2006112fc000081008c00e82d90000494064006300fa000903cc00008101d40ca800072405502d90002490a2000042400d00f2002102370000210798000424112019500004101940388008405100002040c500230122004100f300008102f40288000ca40c5002300c20061005100018100940104012900020406500240022003cc0010501900108020400a2000204015004400a20021c001450210008803040036000404065004400c20006c0010509d41050038c0018c0c404005a0019505340250030c0014401314003600181005403d0030c000b401014001b003d500b403900484000480030412d00f400c3017100009001810dd4090c76080001e06a041a5002300006c05890001500424000480081008c08080000f00404000300395077400009007241a500001803090794010c00003022240a500000a0209081407900000241634142000005008500001002540a50000030209029400d00000080e240a5002c00430172000001020503146f08b3841a00⟩
def w19 : NamedWitness := ⟨.typeQ,2,[4,6,14],[3,3,3,3],58104,[156,240,48,156,0,0,0,0,0,0,84,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 15 367 0 0x277c200108f9cac8002a3e6da200108f9a248002a3e4a9e001097901f800425e365e000a978b0f8002a5eb45080108fabd02002a3eaa3080108fa9482002a3e5b4bc0019796b7f00064e4ad8800a8f902e2002a5e369880048f8b1e200123ddb77000a8f69ffc00183d61f700048f3a1dc002a4cb4ff00060f1bbdc00123c187380108f04d8e00783c0e5380108f0250e00783cf74a00048f0ee08002a4c3b8080378f0edff00c63c3b7d800f0f0edf300783c323b8015130c8d900544c3234c009130c069005a4c2fb38016930beb9005a4c2e6f8016930b9a9002a4c2e68c012130b80e005a4c2dfe4016930b7f300484c274080060f0748200183c1300800c0f04bff008a3c12fd800f0f04bf300483c08e0800c0f0237f00243c08dd800f0f0efa1800c3c2d93c0271300f39003c3c043810018f7a9b8002a15ea4a000a857a3ac001215e7e6000f055c010003c156f98000f013ddb8002a14f74a0006053d398003c147d04000f051f260003c1436a20013810d9f800360571270009095bf9e002a247e270009090ee050012243b7f0004890edf6008a243b7cc00d890c8e5002a243237000a890c07e007824301a4007890bece001e242fae4007890b9be001e242e6a4013890b80e001e242dfe40078909d02002a241d20800a8904c02004e2408e08013890237f00662408dcc01209799aa0048340305003ca80288100bca00ea043be89003090efa1400c243be82003090efa0400c2427a860030907621800c25e66390234d6a68e4030356ce390018d0126d80481403c390258500bae400615e60810468d6a520407e356c88102c4d88e6000421570b8001685012085c1300048156fe0000a895bdd0002a256e9c000549018085b8c000241400c216dc4001e014ce30006c2530980014411f6e0005a14048107d4c0009c11f380002a247c74000a891ee70001514060207b300009051eb10008404408c0012c50ea900028a43960000f090e3d000452434500001850bd000006242ed40003c90b7f0001806232300048d88c68002d3622ed0006cd88b6c00093622c900138d7998c009f35a9a3000a8d6a6440045356ce30027cd5b344005a35301100348d4bf24003634b6910018cd1e7440015343d1100390d0f3240036342dbd0006cd0b688000c042d990012cd0a38c0055b414a300042d010bc001a1403f9001b0100f5400a204032a00058500bac00181402d9000685023540084c000f14020100099500798005404017a002985004ec008a5401290051850041400165400e1000a95002f400ce040075000a9588b1e00633622c3c0084d88b09002d3622c180090d88b03007235e6078030cd6a51e00c935a946c0114d042cc009085b21e003c056c86c0168d4bf1e013b352fc6c0348d4bf03004834b646c0174d1e6210063047986c008ad0f31b00d2343cc0c0120d0b65e004e542d94800f090b649004e242d9180271503c140b643000c24288780054d03cdb0024240f30c0048d0145b0024240510c0090900f4e008a5403d140018100f3f0018540365003ccc0060903a8800a3e0006040222c00a95030d4006de00272401b6c00d95006cf000c54014ac00d8902594048080037e00360400dec03a89003630072540072c04515001b3007254234500de40006a811a0d001620070340054c0020d0014d0036340052800f8d00147009e340033c00e0d00063001c34000fc0318d7980240de35a940903b4d5b202412c352fc0906f0d05102407e340f3090228d01291807e240438601f85010e1409c2403609013850360800a22407e1401b0903a9503d940036241682425e502284055230006390b5850002640523459450000810888d0001e4012369c40000c0197e0000300406f3006c200241222c0001b0102408003046a50000540406f3003c212fc00055812d9000078043cc0007e0100a8c0ca80003604066502d900013890a20000033403ab023700011490798000033403c30195000108101e14051000090040905000930042200f3000360100d8c02880009c040665004e300510002e8100854021880150400f30000d04036200661002880030010087001260400c200781000d8004981001b00174041ce5024f40006300ca8d0016801145411a500783008a100051009481000fc001c341324005e30002d007681055940006c00523409050001200738104f94045100002403e4043d85003640258316142000078499810589404e080001b00a204000480060100a9000a8c0000f018604000300229506494000090006040f35000018060010589400a8c022880000301b0044a45028e402cf30000097128900a940000080063407cd00000100a4d01e1400d8c423c8d5c04bbbc0⟩
def w20 : NamedWitness := ⟨.typeQ,2,[4,6,15],[3,3,3,3],656,[4,4,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 419 0 0x264247011427a86012427a8501241d88601241d8850125e60810435a948101256c881012401b81015400e010154114001ac410d6cd8000494fbc000494d34000493b7c000893a380004138f40004937b0000493528000450110ca8000104c060002046f60001246a50001044bf00012441d00012623980009570b8002140685c13000415bdd000895b8c0008902216dc4002156cec00225338c00095309800205302c002147db8002140281f53000411f1d000811ecc000891eb1001011e7b000411023000290fb7000410f66000810f4b000850d14000890cf90008901202f40001042ed40022425200012424b4001241b00001041a94001241008001040f9c0012405e800104057c0012622ed0061622c9007b5a99100215a949003b56cda0008416c5b34400655b2fc00255b2b400ad5b22401ad4c04402c54bfb400a504912fc900b04b66d0029479d10009479bf0049479ad004943d11009141840f3b400c10f36c00610f32403650cb1000810caec00850caa401010b6d000810b6ac00810b664010108e50004d08e2c0041065d00041065ac004503d2c004103ce40201014ac0041014640201011b800c500fe4006500f78004500f54018500e58004500ca8004100a440145009b40061008b800f50089401e50080401450079800c50077401d5007080045006e40185005e800c1005c40021005580041005340085004a401d5004140205051000e10080400bd00614009900594007e00354007500d1622c3c0125e6078043410c6a51e00895b21e02094bf1e02c94bf1b010d4bf0900c94bf03014d2d91b004d2d90f00c91e61e00891e61b00491e61501891e60f01890f31e00890f31b014d0f30f01090f30900cd0f303014d0b64300950a21e00950a209005508dde009508dc9004907989004906549004902501447801241446c01341442401241440c02240f37803540f36c03540f32401240f30c04240a26c01240a22401240a20c02340517801540516c03340512401240510c042403cfc035403ce4008403ccc01d4028f80424021d80084021cc00d4114006de0089006db00f5045001b3c022401b0c0124014ac02540147c05a40144c015400df80b2400dec04a400dbc055400d8c06540072c0354006fc04d4006cc0654294084020c001aa06010014d00ad001470255000d20095000cf00cd000b701ed0008700ad0007b004d0006f01f50006600b50006300b50004b01f500042032d0003f032d00033016d0002d026d0002a016d07500009c0d35e60090235a9409072404c5b202414903b12fc0908a52fc010424b640502247980704247980504143cc0904243cc0502243cc01042432a09012432a0101241140a202404d0a200c08904502370903242370302541e603025405406540c04d04500cc05102414905100c08905100404d075008c03cc2418903cc0c08903cc040c902882404902880c0890288040490144240c901440c0890144040c9010e1c055010e1404502500360901140940520028890114028810214114006c240c9006c14049006c04085005114049055000d89082400d85012400d810624006c90624006c50324006c20214006c106242140840006390834002d903d4002d10554001b103540012905d40012502340012300d40012106540009a01d4000990b540009503340009302b4000920334000910b5439400020414d0001f408d0001e402d00011402d0000e40350000c40350000b406d00009406d00008403500006403500005406d00003406d97e00008902b222c0006a408c06a00846a50000415b20000e903302a803112fc00020408c0220b6400011408c09203cc00010432a0005240940b64000c90a200008908dc001c90798000950654001c90720044051000041055018801100f3000204114028800149055020801440004501500c800f30004504200c400a20004102a0124008700041042010400360008101501880210006c001041940a4020c6210006304104005a004d42b40530005100914003f0031400360061409406b0304000b4014107502840006c008104503840004801c10ad010c14100009008044140240000780a3425401b00006c052400054022400048012402c09200003c04040003005542940000900c90a500001802242940000303c904500000a01242d40a4020c0000249450000141c90000100490450000030124114000008149045008c00000424906d3cc82811000⟩
def w21 : NamedWitness := ⟨.typeQ,2,[4,7,7],[3,3,3,3],2508,[12,12,12,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 11 437 0 0x1e2a000185788d000615dd900018977490006251b140018946aa0006157043001855bf5c006147d43000c51f35c00315eaa5800c95bf9e006256f7b801893de96003247ce7801891f1ee00625e663903050a38e4065423d3901950528e403540f93900d500f0e4065402eb900d50084e40654013b901357982040c2428881019508de0406541448100d503ce04035403681019500a404035401b81019500380403561db0000c586280003240621bd80000c56e1c0006140311b360001816b940006153ef0003c14d34000f252ab00024549680009252090000c93b7c000c14e8e00030538f4000604ca8000309315c000614c060003012ed4000604a710000c11a940006044bf0003011074000c0623980018588cb0006057124003095c2e000c140621704c0018501885b8c000614032003116dc4001815b560006256cec001894ce30006053098003054c0b000c0409207e24000c51f6e000c147d4c0018901881ecc0006147ac4003011e9600062479ec001890f66000c043d2c003010c3c0006043084001810bd0000c042ed400301094800065424b400195091200065423dc0019506c00006241a9400195068a00065419bc00195046e000654114c0019504380006141074001890402000c240f9c0031501e6000654072c0019501b0000624065400195017a000c54057c0031588bb400e1622c9003056a64400615a949002855b344018156cbf001055b2b4006056c9b003055b224010153023003054c044024152fed003054bf6c012052fc900d053ccfc00414b66d002051e7440161479bf007051e6b401814799b004051e62400a143d11008850f3fc004143ced007810f36c016043cc900b850cb7c006142dcf000d50b6d0003542dab001950b6640035428e30019508f4c00c542394000d508e2c006541974000d5065ac0065414a3000d505124003540f930019503d2c006540f420019503ce400c540a29000d5014ac006540522001950146400c5403d5000d500a4400654022500195007740065401b900195005c400654014d00195004140065400e1003d500264006540075003d588b0f0102622c0c05016a503010256c87804895b21b012256c85400895b20f006256c82403095b203016252fc7803094bf1b01e252fc3c03094bf09012252fc0c0e893cc1500224b643c02892d903008247986c03891e61501a247983c06091e60900e247980c04090f31b01a043cc5400890f30f01e243cc2405090f3030342437b5401890b655003542d93000d50b6490065428878019508dde00c542373000d508dc90065419530019506549009541447800d503cde006540f324019503cc6006540f30c02550144900654051180195014430095404a8801890129f0035403cfc00d500d920062402f88018900a3e006240289800d500a2300354021d800d5008730035401b6c00d5006d20062401b3c0255006c300354014ac00d500522003540147c0255005130035400df801890037b0035400dbc0255003660035400d8c0315001cb00354006fc0255001b600354006cc031509140310001aa00c340066c01950014700c54003480195000ba00454002dc03150006f00a540018c009500057006540012c04950003f01054000cc04150002d00e54000a805150002702655a940904896a5004061406216c80901855b200c02256c801018907884bf02406152fc0300894bf0041214b640500851e601c0c247980503051e600c06147980101050f302412143cc0502050f300c08243cc0104850a20240ad423709037505102413d41440100d503cc2416d40f3010195028804035405109019501440406540360901f500a22410d401b0903750614003624032400d810195001b240654006c10195121404900018e41e3400635019500169404540024100950006c40454001290115000484065400099029500025402540009200950002440a5400089011512140490078c0002040c240007d0215000114025400025009500008404540001901150000540a5400011011500003c02540000e01150000340a54162222c000385058805046a500006056c8000485078807844bf0000c040a200810b64000301040805840f30001004035006202d900018500d40a200006040c200c102370001810798000c2403500c20061019500018102540188018405100006040c500c200c100f300018102540188018402880006040c500c200610051000301019400f30006140c2012100288001810308048400870006040c20121000d80030104880304001b000c042a5018401830c01000630498106940014401214003f001850784000d800c0406502a10002d006010009000c5414500610001b003010614060400048012041e502a100009006010a9406100001e018341c500006c030900015006241e200004803010194019009080000f0180400030031505940000900c041850182000018048107940c080000301204245027402730000094c8501880000140c140000302150000080c540e5006200000103050494ab0831846c00⟩
def w22 : NamedWitness := ⟨.typeQ,2,[4,7,12],[3,3,3,3],1617730,[5834,6754,2356,4224,0,0,0,0,0,0,1868,0,0,0,1610,0,0,0,0,0,0,0,0,0,0],unpack 20 415 0 0x51dfe000e993a3a4c001d3273be10003a63e6da200074cbd955a800d493b2905001a92757a040051e3ea520800a3c7cb9fa8006c1397245000d8272e12a003604e5c23c002f09cb772800d81396edf000bc272da70001b04e5b4d4014569cb69780210d396b88000d8272d70a00a2b4e5adfc010869c95b10006c17902e2000d82f1dd44003603e3ba7c002f07c6d340006c0f8da62005159f1b4be008433e31888006c07c630f8005e0f8b1e8000d81f163c400a2b3e2c77c010867bc6fc000c95378c4800192a6edbdc004e33ddb770009c67bb6eb0005e0f6a00e0018b9ed3ff8003173d9ebb8000767b3d6e0000ecf65268001929ec53d0003253d6b43800fd87ad67e001fb135acf9002409eb0fdc009b83d61f70013707ac3eb001934f3c1f800192a678090003254ce87b8009c679d0ee00138cf3a1d6000bc1e5a81c003173cb4ff00062e7957770000ecf2aedc0001d9e50cd0003253c977a00064a78f087001fb0f1e0fc003f61e3c1f2004813c6efb80137078ddee0026e0f1bbd6003269e17682003524c2e644006a49826c7001478f0250e0028f1f4c703803254e987470064a9d3010e00c953a5e71c0192a73c323003253e735460064a7cdc88c00c9579a4d180192aef1bc4003254de30c80064a9b2929000c94f629d2001929e783c4003254cf00c80064a994329000c94f25dd2001929ef07a8003254de0f440064a9b1ff1800c94761763001928e76fa8003254cedf440064a9939f1800c94724b63001928ed5e86003251dab64c0064a3ae253800c94f5c4a1001929e5c686003251cb864c0064a38fc53800c94f1f8a1001929f31c10003a63c3b820013e0980167483b80802e427876ff802880f010809076fb0000f8f0ec5e00199a6191d000d963c083224191ca008243c3237c028fa78646c806ce9304c02001591e04704002b23de0f080064a99dbe1000c9530dd11c01929e02560003253c04abf0064a785b3200079130ee0e005d0121dc0a00ba0243b7fc020304876fe002e8090edf9006a8121dbec011ba243b7cc037d048762480056490ea99000ac921d1fc00309243a3b0006124874748012e490e74e00184921ce78003092439ce4009724872c480056490e3d9000ac921c47c0030924388c800076487116000c2490e2290025c921c11c0030924382080007648703e000c2490e0790025c92191dc010482432388021ec48646f801dac90c8dc0082412191ac013a8243234c03d34486034800b3890beb9001671217352002ce242dfe40059c48007341e66a801ee0680efd50032c181475400be60402f9a001e5400db206642460064a2877d120192890efa1c0192921df4280325243be840064a4877d060192890efa080192921df408064a24374480064a486e88c0115090dd114022a121471c814fe1403c39026b8280ff141e608101fe2686f7020192890dedfc0192921bdbe803252437b7c0064a486f6f60192890dede80192921bdbc8064a2404abe008a8480957a0115094fbc00007a0295580002f424e3d0000a440d3a3000059c5002b24007cd1170b80003b40ae09800126855bf80000e60ab7ba0001cc0400ac900266445b8c0000ed02b6e2000ccc0530980016002801592003e6883edc0001da047d4c00093428f9c000073051f1d0000e60a0056480133220f66000076811eb10006660a1d880002ce243aa400059c4872c0002c3890e3d0005871217a00002f8242ed40005f048489000015c90385c64464600135457998c005d89ad4d18001c1356ce30017626a6022003008d0b7cc002520a16d5800ddf142d99001fdc2847a6003d44d0528c00e919a07c980262d34046e0011f828085e005581100fe4005740201ea800cde0402eb000c94880426005b995004ec00fa9aa00b7d05b21e004678297e3c0051e252fc6c0422268798d8050dcd0dede0009eaa1bd98010482437b2401944485b2480088010b646000960216c8600878240625a8013fcc0a21e002b212025b14003986046ef0006509065490024d120798600d88240510c019b448051f0007309006e10037aaa00d9e002c324014c400dea4801bf00122510037b003d8920039600309244b64281a8cd0001aa03cfd1a0034e02512d4000fc0382f6d3880201258d97e02c00f40ad4a048113c156c80902c768a5f8120fb0850dec0c07dc921bd808025e242370901756680cda501440900e224820e4300f30900e062808716003d09010e18061292021c2807b5240288903a14a80361204201500f86a021ae4000d890108028625540006390c418680010a01ac3515caca0196e4017b718000408807624004ea003c2cc015202538800085cc100f62800824301380911160000556140265a001efc80351823528000210015b200002dfa203d35001ee06005fe200b9e8897e0001f8b04b64000344e0816184002381800a4c80f3000149c820496880b6400024d0a1440000443540365a8024d0808dc000641820f30000443040241100ca800180004049f280544080046220288000110c1017daa017fd200f3000322e080b4d200a200032ea0806cb3009169002880024090404a4002396080798006a30901a628005bb2007ff8801440014650402a42001b8080087000c4602031a9000fbc4012bc1000d800311808054840057c900036001cb304148e281deb500018c024fe9a05ded4023948010e530005100220a28028ec0002d0044e8680036003eb750004800340620cbdd000024008b21a018d9400021013f28217e61405ad48032f831b80e100003c2bcd1040e00a801de4c0001b02e4d1203fc500001200323820464d001848600295200003c0594008060f500003000306882390500057200001200b22240c2f200af4c80000601baa0203c9d402db68002d1301c60100000604df7040000b00470685c46502190a011918c000024d6b2920020540000080558e2038e9400000407b822054bd40253861930b23eebf08ce7140⟩
def w23 : NamedWitness := ⟨.typeQ,2,[4,7,13],[3,3,3,3],65830,[302,302,40,188,0,0,0,0,0,0,114,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 16 318 0 0xa3bfc001caf4749800394e8e270004a9d1b760009539dfbc001c9f3be1000393e72df0004a7ce56400094f9b73c001c9f36d1000393e68bf0004a7cd12400094f9609c001caf2bdd800394e56770004a9cac1600095792b2c001c9f254f000395e40ab000727c80fc000e4f8da2c00129f1b2f000253e2c6b0004a7c587c00094fb2e15003927658ca00724ecaad400bcbd9482801797973f5001caf2e48a00394e5b4d4004a9cb5c28009578eea5000a2f1b4ca00145e3697c00727c631280050f8b1e5000a2f163be00395ddb7b800729bb6ee000e4f6a00e001c9ed3ff800393d6b438004a7ad67e00094f587ee00129eb0fb800254ce87b8007299d0ee000e4f2d40e001c9e5a7f800393c78438004a78f07e00094f1bbee00129e377b800254e258e80072bc4a45000e5788f7a0012af11b9400255c2fa8400e4985e78801c930bb41002f2617322005e4e63af000727c3b6f0017930ee0200391e1dbec005e3c3b7cc0094786474001c8f0c8e5009726191c4004a4c06124191be000b3c3237001a098646c805d530c8d300b226180d200284c2e6a40050985bfc800a1309d11001c9e0e92200393c1304400bc7826010025cf04bff00541e097ec004a3c12fcc00a67811c88025cf02382002f1e046ec00113c374470022784f50c0044f0762180089e0255f80113d2ab00008a985b6800031398e08001c8a1dbfe005e24323b801a048646f800e490c8d9000b92191ac00a824301a40128485f5c802f090b9a9004a1217346005b242dfe40128485bf98016c909d02001c920e9040039241304400724825f980020902382001c92046fe00a82408dd800724811b98016c9799aa004b82025d40a3aa00078213d458011241d88b00224bccc72025d10a38e40ab0a11e5300111419aa60022280d041e608102ac4846f060045508de040089211bbf001124195830022a832afc0044957540002902a99800057252ab00001049dbe000128938f40004e023528000c126a078000282d3be0000509a7610000a0ab85c00028156e30000500adb88000a051f6e000140a3d9800028047ac4000500c4592002f017998c002f22b66880047156cbf000bc2ad9360002854c08c00140a9808801c2152fc90002e08f37e0017850f44400bd821e6480017042dbd0011e085b56003b410b688003d8216cc801700423d30013e2832d60012e5015840023820237000140403f90009a0807aa0034010084c000a2200f30001414017a000282c458780136988b03002ac2b643c0072456c86c011f4a5f8f0016414bf1b013e523cc2a0047243cc6c04ba085b27800e410b64900390216c8c0097042d90c02340805e5028878015648014502377801064832a60000a106549003a52079860072040510c00e40807998004410037b00112a0039600225423fa80fdd0001aa00ec9a0029a0070d40051c02cba80067805195000870019a2000c6007ed4000fc05468b52812025c55b202407aa2010904bf0241338a1bd8180722432a0100944846e1200e5505102407aaa002d402b2401e61200f05010e2c0088a006c48011441c6a8200500018e40d01a0004c824e44497a80509004be600010214d890001e4017aa026500234444580003005014c800f511a9400009a080d04005590037044bf0000b5025b200009d043cc0004ec080f5202d900002828020500459011b80004d041950001f00804d5005590004440510000268202f14012e401e600043010288000ab0201bd40144000f8020050401290002f0202e540022800798000fc9012e800ab1002880004a080255001ca0010e000ae04070a000e480036000558a00360016a0418c281749000286183f100063030e4080475004ea00044c026c2000a2017c8103438012b3001c880016800ea04017a8000d8013404001200343881fb40036180004804ca042772807b500001e012e1a068b4057a40000d80654100c280000900094101ab80061300003c040e0800060005110000900d52a01b1401f080000300c8410306a00d34004d100000603cf04256a80d19005866000012794c500000801f6201a5400000405722052d400b6643c72090988ba540⟩
def w24 : NamedWitness := ⟨.typeQ,2,[4,7,14],[3,3,3,3],5232,[18,26,2,18,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 360 0 0xa3c8c00227477f80044e8eb700089d1d2600113a392c001a7471380034e8ddf00069d1b76000d39df080021f395900033e6da200087cd124000cf9612c0012f2c1380025e57df0004bcaf760009795a6c000a72b3b80014e562f00029cac160005392a780032f203f00065e365e000a7c587c0014fad1420031f57a040053eaa30800c7d4a410014f92b620022f205c40043e369880067c58f1000cf76dee0021eedbb80043da80380047b4ffe0008f5ad0e0009eb59f80013d61fb80067ac3ee000cf3a1ee0021e743b80043cb50380047969fe0008f1e10e0009e3c1f80013c6efb800678ddee000cf919b60032f1e26c0065e322d800abc501b00157061ce0039e09b1c0113c0e53800e7812870044fb131f8022f5d53f0045e63430004b877040010f0ee0200b9e1dbfe0173c3b7d801278646c802130c0690012617d720024c2e6a400c985bfc8019309d020009e0e9040013c130080047825ff803cf04bf60041e097e600c3c08e080047811bf803cf023760041e046e600c3c3be86008784f50c010f076218021e01ea20013e55c300042cab3e000857a9b80028af525000514f76e000a29ee94001450da88001021b3f000105712b800a4ae24e001491f8ae002923f138005243b838006487702800c90ee02000921dbf8003243b7e40044876fb003890edf300b12191dc004243239400848646f800890c8dc00212191ac002243234c00c486034803090c0630019217d7200c242facc006485cd4802090b9a30061216ff2008242dfcc018484e810014909cff00092139ec001241d20800a483a3f8004907476000920c07e00124130080164825ff80089037bf000920470400b2408dfc004480d31e66a800e0877d1201090efa1402121df41004243be81008480f31e6639006280936c010500f0e4068a03cc7982040a921bdc08042437b7e008a86f6fa01090dede802121bdbc804242377e0084832afc010902aa000d6209cd893700029311cc0005140090b85c0005140210b826000a156fe000084adee80010100a42dc60001455b7100050299c600092400903edc0005147d4c000248f9c0001091f1d00020201481ecc00028a3d62000a043960000c4871e80018988bb40061b1164800b340798f331800615a9910014680e316ce3000e2ad9a20038d04e626022000410f4440131a1e768003342dbd0004285b32003810a38c001aa021780015403f900120807aa004010084c0092a010080031401e6000c2802f400181004ec008aa009480205401050002a8017a0049588b0f008531160600fb5e60780020b528d804095b21e00692b643602724019097e36039047986c00948798d80ce10f30f0011a1bd98001242d93c004085b24802090b6460059216c860172428878010a8079f8008100f39003aa01e6600a04028f800848036d80109006cf001aa00a560045400df80144801bd80609003630052a0039601804006cc014a86b501420128c001aa06d02002a6002b400534017a800a5006d5001470192a0019e023d40021c004a80031804ad0003f0191a0004e010d5e600900a6b5281200cd03662d901202094bf024161a0798480b5404a4600a480870c014501c400870a008500d824062a031402640051120045006c240f2a059400362410120d140708000c72218d0002640a1a2a5402a80001020acd0001e404eb4e20000204041802c802d24458000121028435280004455b20000602034c0244017112fc0002e096c800014500660798000a81022a001202d9000022846e0004490654000882035405100006920514016401e60003810288000d020454010600a200050101aa00a2003cc000828062005080144000a040090010e0019040290040400360007020114001b000f8208d40608000c6016cd038a012300f0800288039040ca0048c000b40160204940006c01d02039402c80002400681034a02040021802c4000240308217140348030316c900003c1f20418680ec80001b002020002401b24042000cc054400007807810000c001aa00012020d40728045003a40000300e41050a006400e100000604c0429680b5009060000127a0900000805aa04f401a8000002004d040a14e231088c400⟩
def w25 : NamedWitness := ⟨.typeQ,2,[4,7,15],[3,3,3,3],326,[2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 8 413 0 0xf53700115ea4a0022ae19400453ddb8008a7ba500115712b8024ae24e00491f8ae00923f13801247e258024bcc1020890a22040aa11bc081240368102a803702055028000d6204d6e1c000820486cd800082d728001153ef00044a69a000853a380011271e800114090654000114c5700020980c000812ed40008a5388001146a500020897e000811074001020485c2e0008ab82600114090b71800114090b6e2001156d580024ad9d800414c26001129816002040903edc001147d4c002481207b3000228f58800811e960008a3cf6001043d98004087a5800810c3c000821842001042f40004085da80081094800092125a0012424480024847b8004906c0000820d4a001041a280020833780041046e0008208a60010410e00024820e8004904020010207ce002140798002080e58004101b000082032a0010405e8004480af8008588bb4014b116480315a9490062ad9a200c55b2fc008ab656802156c9b0062ad91201054c04402c297f6803952fdb0090a5f9202a52d9b4014a5b248021479bf00428f35a00650f444028a1e7f801141081e76803843cdb008284903cc90090865d00045022065be00410cb10010a0440caec008216e7801040a816da002142dab006085b32004108e50008a11c58011419740022832d600450516c010207a5803040f42002a81e720145028ec01020295803040522002080a320145011b8018a01cb00114032a002080522004500894008200f30031401dd0040803840085006e4008200bd0030401710040802ac008100534008200948011401050080801d4008100384030a005e8010400990080800fc0081001d403031161e02a622c0c024ad90d80c95b2150092b641e00a56c824044ad90180494bf1e00d297e3604252fc3c010a5f8480894bf0303127982a0084b643c0548f30d80a91e61502523cc1e0424798240348f30180290f31b02121e61e04a43cc240448798181810b64c008216c9202042d90c020846ef005508dcc009211b9202241953002481201952402082881804903cc901120798c02240f30c08a8144180410144901120288c02240510c0848079f804100f330092014460204021cc0408036d8089006cf019200d860224014ac0408028f80c900513012a006f6022400dbc06a801b18149001cb012a0037e0304006cc0a483501a00035402340054c06a800a680750014a012a0028e07d4003cc01a800690075000cf032a0018600d4002f404a8005d00d5000b704aa0010e0354001ec02a80037813500063032a000ae04d40014404a8002582150004200ea0007e0b54000cc10a8001681b50002a042a0004e10d5a9409064ad90120895b200c04a0684bf02424a97e0180952fc0104296c80a0252d900404a0881e601c08a3cc028324798030428f30020890f302410a1e60082142880904a82502370904482501440908482880204902a01e61218903cc041120510081240510904480a20208900d82412a09400a224192094006c24112094003624312006c08224006c9044800d8208908a04402180031c8814005a50228005b2035000b4416a0012080d4001b901a8003620b50004a40ea0009082d4000990fa80012a0d500024c1ea0004903d4000910fa8c501200004084340007e02a8000fa0750000c406a0001680d40002601a80004a0550000840ea0000c81d40001505a80002203500003c06a0000701540000d05a832222c000628420208d4a0001056c80008485a02c897e0002041100442d90001021080420798000c104405b2000450a20001120c8022046e0004107980010a088042032a00041084011014400020825021008403cc0008209404401100a200020825019008401440010204800f30010a0c80420051000410440310021c00208320108006c002041100c4001b001020d40880430b88003182904228002880e14003f00c28006c01c503a0e10002d00c080048005508a0410001b00c081504880009008042a83c40002405021d40480000f010d08a0000d82090001500820c80001202022880000f02020740000c01821140440000480c107a08200001808084507100000604043281900c60000128c504400000a04503a0000060490000081aa0540e400000204508a6520c08c40⟩
def w26 : NamedWitness := ⟨.typeQ,2,[4,12,12],[3,3,3,3],52851708,[172956,172956,19596,172956,0,0,51690,0,0,0,48138,0,0,0,0,0,0,0],unpack 25 338 0 0xda88003dc8010da400051d1410d9f8003436810c8ac0031cbc10c8400014df010c81c006a30e10c7b0005978410c78c006339010b85c0011f7c10aa4c002b8ae50ee02003dc8010edfc0051d1410edf6003436810c8ee004515c10c8e80014df010c8e5006a30e10c8df002f03410c8dc007ae8c10c8d9006339010a8de002b8ae902dae001621490a3aa004ae20d052aa008a940d00f2a005e05110e5810001bc050e580c001bc050e3d10001bc050e3d0c001bc050d1410001bc050d140c001bc050cf910001bc050cf90c001bc0507e924011f7c90a38e404d7bad0528e4029366d00f0e408a6df100bae402c68f10084e410607b10a220404d7bad0512040fb2b6d03ce04025e40d00da0408a6df100a40402c68f1006e040ed3bb1001bbd203b100000a8914001bc040ea900007d5810e580005e05050e3d000659d45000a892036000001bbd14001bc080d6500007d5810d140005e05090cf9000659d490c3c0000b4d81007ca1202f400010263142ed4000c8f20425200006a171424480008fc9141fa40001e61141b000008440a41a940008f87a401c59a800243e9010080003ecb040a8c000126e1406c0000a3a40622db0004e153622d20004e153622c900112dbb53011000a1b3c52fc90006f7e343d110006f7e343cc90006f7e34033600c0b7cc002bf9850b7a8007ffec100a73a302dbd000fe13142db40004b911400e2d0c0b6ac00d75e810b6880062634500cd80302d99004396b1423d30009b0734031314c0528c011aa6c50516c0009fc6d02db5b300508fc403e4c0038090103ce4003fff0d028ec00828a01014ac003d4a0101464003fff0d010bc006ebd510109800b1a3810102c002c68f100cd804003f9001781a0403e7002ecd40403de0007f294400def1000f54010b4bc100f0c00e8e67100bac00ff1691031d824002130049ffb04020a000001b4402010000ceec401e6000b18114017a00231b714015600180361413a4cd0004ec004bb7c5004c80004cf91004a4005c77f10038400593c51002f4006596510026400099191001d400593c5188b090006f7ed88b060006f7f188b030038298d4bf1b001bdf8d4bf03001bdf8d0f31b001bdf910f303001bdf8d0b661007ffec100cd80302d97801341c24029ce8c0b64f003f84c10b64c0012d6c90038b4302d924035d7a242d91804582d242d90c0658a10423778009b0734033ea480511e01491181051090009fc6d02bcfa30091c04803cde0006090103cc3003fff0d0288900828a0101449000e1e4d01443003fff0d00f5100b1a38100f4e0082075100f45002c68f100f3f0062635100f3900bb350100f36001fca510037bc4003ccc042d2f040367803a399c4028f803fc5a440f891d0006de00c59c41006db001685b1006d2002c604900522008c6dc900516003006d1003810004c8d1049ffe4000df801c1492400dec01bf07c400d8c0164f1440072c01e38144006fc00264644006cc0164f1441e79210001aa02c9e20d001a70029710d001620029710d00153002484cd0014d00085e4d0014a00085e51001470061770d000cf001c268d0003f005918cd0002700252a0d4bf02400defcd0a202403eb62d08dc24079062d00924db009492480510240ef6ac505100c00e7b8905100402c854d0064f5b00a513c803cc24122dbc503cc0403f3dcd0288240378f8d0042a4300a20300d929240a20100959a340510900fcf73405103009cb1340510100fcf734036090229984402889042280c401b0b0086a91401b0a0086a92405472d0022cfb2001b0902f0251401b060064f524014460072d21400d8b001b424400d8a001b424411cd770018ce12000d89018ce11400d8100a1f5c4006c900a1f5c4006c100a1f5c42eaf4d00018e4364d94d0016a4012dc0d000264052e28d000234012dc0d0babd340000810d9365340001501cfc0369c40000d2c4b65f80000d2c4b622c000101c7340bdc6706a50000193d4d5b200005b639101f02c412fc00034740343cc0000d9b3340351ccc004aeb202d90000cf2114021f9080087e41023700013cbc04004c68c065400089940101966f200658e4405100001c6a81001e61300b34e4802cd39100f300009100040b3a804028800033ec8100d4733007f95c802828d1005100003e6a0404a4000493504043800049350402bd70800f3000526b0501b6c340022cec8008b3b100288001fc5f0402bf5700087000124d41006c0002a319102c3ea4000d80024a550404e5a10001b00021f781004c8c50334f1500d7e9b30006304adb5804011a6900016800a8f48d00646b5004f40500234633006338440014401b5db4100be4140002d00230ca340600d8c0006c0079e48100048006e9151025c084009f558c0002400f8a7810046d0400008402a39c3401323140cd3c54035fa6cc3e31c020000784adb580404f40500234633007c53080001b01b5db4100be41400003c0230ca340600d8c000090079e48100006006e915101d7d24009f558c00003015bd0010070a6400000b0094863401c2990000028025218d0746eb501bea790000024256074d00d7f84000005000ddd340f66d9400000c003774d025a645004920d0006f7e2000002006f7e1419926d4015d794000001005e023422edc9404d77b32457f008cf918010b1282c0⟩
def w27 : NamedWitness := ⟨.typeQ,2,[4,12,13],[3,3,3,3],238806,[1080,1080,84,1080,0,0,168,0,0,0,0,0,0,0,0,0,0,0,0],unpack 18 471 0 0x6d20000a80418030005d0b5d53c003e490a8de002464bccd50010e4428ea8010e020a55401ddcd00f2a004388805e500043c6a66070003121df43800a890efa140054287470e002a2439cc70015121c443800a890e071c0054486e8920093243744700150a1ba23000a850dd11400a8286e882002a1434504002a0a1a2818015050cf91000a82867c860054143378400150a19bc18015050cc310005428661860054141518900900a080448077497998e402708ad9c72002a440402602947203a5140f939024f9a01e1c80871100bae401f2880427202374428881009a920a24080e94d03ce04027a681451600a62403681021c220148080c551006e0409ea8801c02057344006b102a4a2a99800004850ec40000a24875480005124396000028921c7a00022890d800000a8486b2800054243450001381202702033e40001c8a01c8202f400002a0a176a00075c9092d00001e48489000165241fa40001c920d80000678906a50003ae282010001c8140f9c000150a03600002a090195000114480bd00002a24057c000150a024641e6630003f1ad4d18000a915b38c002ee8ad9360007b45301100048221e888000a910cb100073428657600501142dbd0007c0a16d580187450b6880016c085b320075514289b000348a11e98009c6d08e2c0007e2846f2000f7341e7b00034820cb5800f445014a880a5180035410016880a248003e8101eb5807c9800bb2503e04000e8681e7200727340a3b001448a02b0800658501de98029580010050146400e4e68084c000cc0403f90000aa201ea8005dd10195e001e18005ac500e58000602806540003004081f800426000211401e60006c0a00dc8001511005e8001b02802640001544012900118a20070800a69100318000f688017a002704400990001522003a800a6917981e003e46ad90f000f9452fc6c00872297e060033d10f31b0019e887981800cf4437b3001c9121bd92005d090b64f000a4485b2480298242d91802121216c860187090a209001444846ef002bca41e6240051120ca920025090463100a23c002a010510300498480efac03cde00f3f481e6d800f4240f30c0303120511200b4090145b003b4480a24802ac240510c03031201e9c002a1100f3f001a488079c800bd4403ccc00e5a201b3c01669100a3e00bdc8803708007e240c7e8003d88006de0059408036d800544401b4800541200d8600151100531002464802910014d2401458002962006fc020d110037b0050a8801b18029a44007380034a200396009c11001bf001268800db0006944006cc014d22067e502c7c802d9cc001aa02d5a0800b100062440051c0168220010e001511000420000c88001f8031c44000cc0003220004e00e29179802406548b528120546456c80902a32297e0481d8914bf004040e88f3014001b44798070018223cc028006d10f3024040e887980202074437b080023121bd83801c090dec100038486f60600462432a0400e40a19501807c850a202401ce6851006021c1400546007c8808dc2401ce2846e06021c1403366046e02002d140054403cc06021c141950900510a0ca8200138906540c05284832a0200a2241440a00bd1204532014409021c0a0266201440300590a0258201440200210a03182014401021c0a07985005e8d0309900798481250501051007981804385020c1007981002785026c1007980812505028828024c48092080288240a10281440a01262400a8401440604621401f86014404019e2404684014402051c140510a00931203c8200510902d20a028828049890114100288180a38501f610028810032850211100288081528501292401f8280948600fc2404a4100690a021c4801a51010e0c01f8280870200d214036090118a201444812d9100a20402ee8804392019e44021c20013a2010e0806791006c2c00a8280361403182405d08009f08006c2401ec280360c00542402e8800360a007e2401b0100bba200a258015090051280630480289202ee1401446002a120174400144500180a004e400144101290a006c500f00901b32000542000d8903810a006c28081d1005ba0006c1800d85003608005488048100036040b1c2800d9403c01402408000d92058e1402e28000d8a00de14006c300692200361000a91009020003608163850018e800208823b940669200031c821c0d0018cc01a46800c6201ac4400428000b5201d8b4005a3006222002d0805711000da4008c88006c2004644002d9015a220016880ad11005d200012500708d00bd200012280288d0006e80280880037201b634001b500a022000d88049110004a807c88800252047c440012700f2220009280f91100048c04f88800242047c440009a01b4220004c81871100025406d0880012602b44400092006e2205c2400009100439a09f94000081089a1a0003d8081cd0001e8001c88000f202c6440004500fe22000208028910000fc0144880007a01fc440002d00f91a000148056910000940298880003e00d0440001d0061220000d8003910190200000a8021cd00004c018c88000220220440000f01102200007002e1100003406f48cbf00002434622c000121a203fc4000a86001f886a500000542ad90000150440a68825f80004b6343cc00012c22007e302d90001c81202efa023700008f4a0ca800103890137100a20000ef05001c980645200f30002070a0204200a20002130a0057300cba400a20003d81400a28001f8401290000540800a90010e0001ec480529000f30001a44809c10005710007e1002880001502010e000721100360008528809b50001b0001a4483fa940cc0200840300063022140204b65003008000b400342340d50a014c1001c8180028800e58501c9200016800ee8d01b328000d800918500048009688817714032920040e300009001380a02465025b08051d8c4432900003c103441003f280436400a1460000d806542404c4800007803ba3404e0a00294c0000900da4480003002d0440a38801380c000030093c4800a9400232000005800a85002a2801f2400000a01e0120d265005b2800001206543400548001f8800001800542801e1000271803902000005022b0a002a5005dc4000008002a1404e0a00c60800000c0cfc280229400cf2008402000002014d0a027050033c8023a0800000411a02829b94015318b69a223d0020255c0⟩
def w28 : NamedWitness := ⟨.typeQ,2,[4,12,14],[3,3,3,3],427560,[1860,1860,462,1860,0,0,348,0,0,0,0,0,0,0,0,0,0,0,0],unpack 19 442 0 0xda400015c042a9300098a50edfc0015c0432370002b890a8de0026105e66a800744d0a3aa002b53423da800390d052aa000e5b400ed4003ca800e8810309d00086a0007b0439604002b850e580c00ae1438f44002b850e3d0c00ae1434504002b850d140c00ae1433e44002b850cf90c00ae14100890070257998e40244b428e3900e88d08f4e401d13414a3901806d03e4e404ffb40142c002139013d45004ee4032e942888101d10d08de040573341448102898d03ce040505b401b8100ba1100380401d444006b102f34d5b8c000120256dc400048091ecc000120247ac400048010ec40000e7143aa400039c5000e480e580004501402822038f400114050d800000e724359400039c50114080d140000391404502033e4000a08500bd080bd00000ae140123202ed4000bd0509480000391424b4000a085091200032a241fa4000924106c00003a2241a940013f85066f000207240138201008001488503e70000ab140b64000744102a300027c1406c00004805017a00012014057c0002ac90074507998c005ca35a9a3000198d5b38c005adb53011000a74d2da68000ea343d11000918d0cb10001ce142dab00015cd0b6880019e342d990008bed0a38c00262b423d30001ced08de40014a34196b000504d0105cc0528c002eb04145b00023ad051240043b340f93000738d03ce4007a2b40a3b000e6ad01584005e834052b0016b6d0148800352b40519001e8ad00f54006b11403c300030c100e580014a14032a00090c10084c0096314020a001bd0100804007981401e6000f18500774004581401c200060c5006e4003bd14019e0005585005e800558140156000c545008530004ec007ea940835c0012900095a5004140020f4400e10031685002f4006b11400990004811001d400c5a4622c0c00576d7981e0057335a947800e88d5b21e00573352fc7800e88d4bf1b0032eb52fc0c001dad0f31b00076b43cc0c001dad0b64f00208b42d92400d20d0b64600205b42d90c017fad0a21e009c3342882400390908dde00d9e342370c0057cd07989000e4241952400642d02958c0196880511e0089a041442400402d0510300450340f6f300831200f37800b94103cdb00094b40f30c01eded02889002bcb40516c00b0ad01449004e4b40510c01eded012a2000ae2403d3800570900f3f003422403ce4003b4100f33007ec24019520028f80039c1025688006de0002d0401b48009f09006c60027c24014880198c90051600663240037c000df8032ca90037b0082b2400dbc007391003630091244007380039c9001cb0053d04006fc003189001b60000624006cc02448901d1140414100c174c001aa0301b040058800028d0014d002dd340051c0184cd000420010434000fc019f4d0002d004ff340009c025f8d798024057335a940902454d5b20240915352fc09032dcd4bf004032eb47980b0039c91e601c00e7443cc0900cbad0f3004032eb432a04001e050ca80c003c1428809000a2d0a200c0282242370900702d08dc0c0282241e60300a0890654240001b419504000f0d00480c06540c019e241950100006d00744c01d108051024029a141440301230505100801233401d1301440101404900744c02f34803cc2401b0140f30301230903cc0805e81401d1300f3010228c9024fc802882400c0140072300a20301410902880801233401e4b00a201018d8900bc4c0144240663240072300510300ea050144080246340145b005101026e85010e24019e240438300a145010e04019e1403609019751017590019b0800a22403a2140288101d2c900872405a024021c20036c900870405a02401b0a0189c90078700175e8006c2407441401b06002b89006610006c1404ef2401b0101d2c900512804ca240144900f8c900014800511800e71401445013285006eb00051040228a400d8a0228c90157f0021de80036240ae61403db4000d85014a0900360c03a41400d8200738903880800360402eb14006ca026389000e50031588001b24035c14006c5026385001b0c05ec24006c200cd0901c088001b0408e9140bcd501311400063905c40d00168c006034002d900358d000b4400d6340024a000a4d000914002934001ba001d0d0006e404b234001b5001d0d0006c404b2340012a00e08d0004a407fe4400127009c8d0004940382340012301110d0004840554340009a00ae0d0002640962340009500ae0d00024c04b0340009200910d0002440962341ede400008104158d0001ec004d340007a001cf10001e4030834000450087cd0000f4021f340002900134d00008c02b8440001f00ae110000740183340001b00134d000054043e34000110087cd00003c021f340000d010f8d97e000046cb622c00011b2d01c990002b8c6a500003842407b3412fc0001ee4d0f300005703401d4302d90000f5490a20000072040414202370001224507980000722400ed3003d8201950000bac501c148014dc4051000000304024930077a200f300021785001d4c01f088028800039314036930057c2005100020705010e00027f2404cb2003cc000558501141001cbc800654400a20000e704027c40043e20021c0005b8501a4d0022388003600027c14003940083420006c000d74504a714058f9007920c0018c0861304005a001cc0d0432d400af90024a8c00144009b414003f0003e4d01b490018f8c000b4004261410cb50019230001b004d4c501d054018610000480087614101d500e8e40054f30000900351c5032d140d72900432cc444f080001e071730405705007bc4006d5300006c02a54901a3500000f004ef3405705003e7300002400d14900de1000006008b8240c184003e7300000c0487890073940057100066cc00002807b02418815004da400000902d60d00001801d124015c4001fb3002ee2000005015c050039d400e94800001000e714057050003e30082820000030195c500739400571000480c036c0800000806571405705003a6300ef4200000102f3450311540174cc4b030884de04064680⟩
def w29 : NamedWitness := ⟨.typeQ,2,[4,12,15],[3,3,3,3],3084,[16,16,8,16,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 11 378 0 0x3237000c9052aa010343450400c50d140c031433e4400c50cf90c03141008901450cb124053414a39010d03e4e40214021390051004ee4034428881020d05120408340f381004900da04084401b8103110410001ac410356e30001495b710005247b30001491eb100051401203600000c50d6500041405203450001c502480cf900031405202f40000c50bb5000824252000049092d000124052024480004106c00008141a94002050402000a2406c0000890f4440093432c4005850caec00b142db4002050b6ac014142d990038502c4065d000a04196b006c50516c003341449002c103d2c004140f390094d028ec01b140a290028d05cc014ac0061405190094d00f5400a14020a001c1008040061401e6002c5007740120401c200185006e400c14017a002c500558006140129002c50041401014171000e1002c1002f400914009900305001f80071400750088588b0300425e6078020d5b21e008252fc6c030d0decc001242d93c01c9004c0b649015242d91804490b64301d2428878030d08dde01234144780c4905109008241440c0349034c03cde0392403200f30c060102889011240516c004901449013240510c06c9012a20012403d38018900f3f0070403ccc044900d9e009c4028f804a902b0006de0192401b480249006c6007240148803e90051600da400df80ba90037b0142400d8c0589001ce002240072c03c9001bf00404006cc0589081408d0001aa0333400588034d0014a002b40051c08cd0006f0063400108046d0003f02bc4000cc013100027037c5a9409040d5b2024103418412fc09020d4bf0040c347980a02111e601c0c247980502110f30240c343cc01030d0ca810009428809004d0a200c032423709024908dc0c03141e60300c906540c07241440a01a905480510241014144050189010805100c0814144020105028805100410140f30a01a9070803cc2411140f305018903cc0c0c240f3020305070803cc0406140a20a008d02882416140a205008d02880c0c140a2020105014c02880411140510a01890144242214051050189004c01440c0f240420051020305014404222404383010500d8240c441040112002889010500a2040824021c90205008704081401b0a030902100288006c24101401b060089006c140c1401b0102050051280c14014490205005118022404c00144501e9005104081400d8a048903500748003624101400d85048500360c0a1400d810789005002e8001b280594006c90785001b141214006c30285001b041e14205020402030006391c0500168c04c4002d902ed000b440bb40024a01cd00092402140024501cd0009040134001ba01ad0006e410b4001b501ad04100006c400b40d400012a022d0004a41fc400127023100049415c40012304b1071000048403b40009a064d01b00002642cb4144000095014d00024c1a3400092031101f00002442bb43040000810c0d0001ec02340007a00910001e40a440004500cd0000f4033400029008d011000007c08240001d018d00006c024400015038d00004c023400011020d00003c08340000d039197e0000f34084222c0001cd039000cc6a500022256c80005910850048c4bf00019243cc0006110b6400112428800008908dc0016241e600008906540016241920144000145078803cc00141411200a2000345008c078801440012140438000c9004800f3000a140b40122005100288000c101d0028800870003140f401520071000d80008100d00408001b000914185037402330006305a010894001680083437501130005100e050054081004cc000b4006143c50001b005c5039406100004802114445019400f30000900e05041418d00cec58c80001e0cc04105014400a300006c0a490410004c0000f02124105006b0000240549011402500000600f240450164005300000c1109021401300000281a2424500f4000009068d010800001804140440192000005028501140208000010041410500f20000030505041407c80000081414105004402e200000108050d14044cba08cc840400⟩
def w30 : NamedWitness := ⟨.typeQ,2,[4,13,13],[3,3,3,3],2148,[12,12,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 11 263 0 0x7998e403440f939048500f0e40345e608100d105120412240368100d1001ac406455330002450ec40003243aa4000c90e5800032438f4000c90d800003143594000c50d1400031433e4000c50bd00006142ed40018909120003241008000c57998c006456ce3000d14c0440034432c4002050caec006142dab0028500840b6880020406102d990030108f4c00614237900205065d000814196b00485065640080414a30020505124002040f930030503e04006140f3900505028ec00214056100205014ac0061405190050500f0c007c40213001f100384003440075000d17981e006456c87800d14bf1b0034437b3002890dec900c242d92403890b646008042d90c04890a2090062423778018908dc9006242370c0289079890060419530018906549014241950c01890511e00a241440c010903cde012240f30c058902889008040516c01090144900c240510c058900d9e007c401b7801f10037b003440c5030400c30006a80a810014d002440051c0591000b7004440021c00910003f01644000cc01110002701c45e600902516a50240f456c80903d15b200c04c52fc0905514bf00c04c52fc0101912d902404c4b640501312d900404c43cc0901910f3004064428803018908dc24062423703018908dc0406141e60301850654240414195040105004806540c091419501010505102412141440301850510080614144010485058803cc2402140f303018903cc080c1409200f30103c502882412240a203030502880806140a2010489010801442414140510303090144080c24102005101020500a22406440288100d10087240344021c100d1006c24064401b0500d1006c0403440144900d100511403440144100d10250003624061400d8500d1019000360406140640006c90185001b1403440640006c10185061409100018e41234006310091000b640444002d101110009140444001b900910006d40244001b100910004a4084400125019100048c02440012102110002640e4400095019100024c04440009103910614091000020412340007b00510001e404440004502110000f408440003500910000b403440002900d1000094034400021021100007406440001b0091000064084400015041100004408440000f019100003802440000d041188b0000945a940002514bf00012443cc00025102080b640004140620237000185020806540004140820144000285030803cc00121406200a20003050388014400101404a4000d1010e00034403cc0019100a2000644021c0030900360009440640006c001890a94109003cc46840018c09c0412501040005100785000b4012440650001b003050004800e440c5012400009009050a94109003cc0001e0a20412500e4006300006c078903900000f00c3406500002403090000600e440c5012400000c090909140190018c0000240624044000005030500001006240f500620000030245019003080000080c140650064012200000106050494b0486b44⟩
def w31 : NamedWitness := ⟨.typeQ,2,[4,13,14],[3,3,3,3],7071,[34,34,14,34,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 390 0 0x34b3000228688e000450c7b0001821dc10003043b7f00180808c1e66a801168295500b4d00f2a008a2010d400c443960400c2872c0601850e3d10030a1c7a180614252090022bccc72044d0a38e4051a0a51c80d1402139052881140013b901c2bcc102045103c6028902004903ce040b9a01b4081144022000dc080e2411280e90001ac41d1b309800012660c400024adc60002095b710004123d980008247ac40010287620001c50ea900038a00480e58000b8a00480e3d000b8a17a0000e240190176a000b14252000022849680004509120006120d8000112403900d4a000a0410080026480d80001457998c00e5ab671800a943d110036086588008a50caec0020a16d58003142da20010285b32001c5065ac0024a0a51803194145b001e2828920014503e4c0050a079c8022140a3b005e280a5600745014640110a01ea80041403c3000888124002880109801b04020100108803cc00505007740040200e1000714019e00192802f40082500558009ca0ad0004ec0038a009480131400e1005688017a0020500264001ca003a802b140a20f303c008b56c8780174ad90d800490decc004d21bd92016242d93001d483c202d92401c085b23002090b643026921443c01a340298044808dde005820ca9202d2411180a23c019a41440c042083d300f37804a4849b00f30c019081444805c90144901c92028860562404a8800c48079f802e100f330141200dbc00d2401b48028480363005090052200a1200a2c0142400dec0524801b78022100363018120039601e24006fc0054800d980c11074a0a14065180035417304005340328800a38164d000870009a0007e04dc4000b403c68001381dd1006825f81207c94bf0040d8a3cc05807247980700e487981206c50f30040d8a1950400314288030122846e1201c508dc0c04920f301809141950400a2801301950302248222014409044282880a038502240288060285022402880400850444028802060504c401e6120b0503cc14070a060803cc0c018a079810241408900798083a140a209074281440a038502880c120a05101013140a20107428083005109086280a20a038501440c12120288102414031802880845140438901248087060289010e04019202d0040400511201c500a2040c92010e481414021c10284803614014902480032001b09032280360c00c9006c140d8a00d80819240144a00a48028920505005118019200a2281b1401441028480e401a10006c481f1400d850584801b0606c50036080412006c084c2405900036483c140b100036281614006c30364800d8400c5001b0423920cd40888000c721d4d0018c403620016c80b34002d300d68005a202d1000914039a000dc829b4001b501d6800366022d0006c414da0009482a4400a801d000049c089a000928203400123045881d400012101a6800132138d00025c009a0004a8223409e000049819b400092038883c4000091024684b503aa000040833340007b00168000f201710001140da20001e81b3400035011680005a008d0000a4049a00012802340002300f880004206f100007c03e20250000074089a0000d8093409e00000c8083414600000a8163400011047880001e06cd003800001a0f4d016844580004cd0518006301690d4a0000d156c80005b8839c0139806484bf000118a1e60002d44029016c8001e1428800004081f2023700018283cc00008102c4032a000545053400f9014400006082a200f300076282a200a2000242805300c9002880047140438000c080798005c502e8024200688014400040408200368008700044a08500504001b000505012801320006c0036283ad02ea0244c0018c2c50a11d40466000a202305002a0007e002510458014b0002d008a2857500658000d805a14182808100004800c0a189404a8018300009011c2877d07fa00003c00d341d280a1002460000d817c9072800d300003c04448175000024050481840000180a64838501ca001cc000030421201d40028000014020904ca010400d187d88000024e78a000030111404a008c8000014130a01d402e4000008010503ea037200000302c280e5004a0014c092400000406c503ea00940029817880000041f8a1bf404c67dea164c8d9c0⟩
def w32 : NamedWitness := ⟨.typeQ,2,[4,13,15],[3,3,3,3],77451,[484,484,242,484,0,0,182,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 16 317 0 0x1a118001e1439654003c4bcc10203c9105120403c9201b4080f2440792807910001ac40791b30980001e2660c40003c2adc600025c95b710004b923d9800097247ac40012e08097202f40000b608001102ed4001e2084a40000785092d0000f120d800003b041a9400076282010001e4501b00001e8a032a0003d143d11002340865d0000f050cb7c002d0a1962002579432bb001a8285b680033a50b6ac01018a16cc800b5141974006972832d600f28505124003eca07a58001e140f390071f28147600c625028a4003eca0295803369405190071f280414000f0500774001e8200cf0003c1401710007a08025200240500384014ca2005e800780407a08003a801a505e6078023f8ad90f000b715b21b000f921bd980041a437b2400b4485b260045290b64901f29216c8c014fa42d90c078e4832a48086a90511e00e5d20a2060167840f378077248495a00f30c0024081444807ca1028830043c20289202f0a40510c08f3480799800ec900f280036f0016c9006d2004b1200d8c003b4401488012c48028b000ec10036f001e22006c6016944006fc00784800d9805a4903c8a04234021198003540a0b040053400d18800a50025d1001470339a20016e0022440012c005b88001f817e91000270449e203c886a50240790ab640481e42416b2097e0480f2252fc0102d628079407980701e448f300a03c910f30240b58a1e600816b142880300b64846e06016c507980c02d8a0124806540c0458a080880510240698a0a20280b71403d100a20180f2141440200f44807e2014401056e2825d200f30902d4281e60a02dc502d6401e6060004503cc080b60a01c8803cc041da8a015280288241234a05102803e140a20302d8281440401e8901e4401440206a45034d400a2120a025009c400a20a0228501440c1030a02881020614122100288081e31404389003e480870e00049010e0c03d0a021c08001240e210014448079140288101e6480439203cc500870407992025900220400361201e45006c140b60a00d8080f3140144901e6280288a05b050051040798a03c1006244001b1203cc50036141110a006c181301400d81071a4800d920e349001b141111200361813014006c1071a483c8501e4200031c83c834002d9018d88005a2031b1012e800048a00f4d016a80003720dcc50006d40a022000d8826ec400129070d880024e033b100049412c220009181fd441afa000090804f14226600004c837514162200004a806134000930625880012405ab10f68a00012208b510882a06bc400008105ac68000f2007910001140b5a20001e816b4404ba00001a8005340002900f2880004208e1100007c084a20000e81fb440001b0212880003207ed10563800002a04ec90000440f22200007816b440000d069e8c45800071110358803b921a940001a82829a416c8000064483e4401761097e00025d143cc0005a8881dfa02d9000045285100000f09047c4003d1023700003c083cc0000f01034c4032a0003cc505a1402880002ea50662401e6000adc503bf401440006ae50532400a2000d3c5007840087000078100f3000a6120535001a84001d1002880003c0801d400c510010e000b514088a00718800762001b0000f0101308023f20006c000ee282d650340a000318042334340a80060c0014405440a00594097a80005a00d3c50e32a0003600ad0503eaa0318c0001200624288155018c600004809d31431a68338d001a8626c320000782fba083505012e20000360717241c3e00001e0337240a6a800b9000009011e1209b3004b4400003001e810628a034cc00000c11084805d500000a012c484415001d2004b0c000024cc2920000300f32403ca00720800001412e0a01e540166400000802e4503c8a02ba200000302d4281e4501a1100000102c6140f228026900ada40000020e2850cb2a29412315f484d5c0⟩
def w33 : NamedWitness := ⟨.typeQ,2,[4,14,14],[3,3,3,3],1014,[6,6,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 282 0 0x3237000d2151bc00697998e4036851c7201b402139030a009dc818579820403685110201b4006b1031ab74e000651ee700034872c000314064071e800314345000192032033e40018a17a0000650bb50006484968003241a9400192f3318012d6a68c0036ad9c6004b530110019a97e48006d0f444006687992001b42d99000da14718006d0528c003681e72003340a3b000da02b08006d014640066808dc0031403d50028a01cb000c500ca80062804260061402010030a00f3000c50077400628037200314017a0030a00ab000c5004ec00c2802520091400e10048a005e801c5002640022800fc0011400750048af303c012d5b21e0096a5f8d803343cc6c00da1bd9800c90b64300368510f001b42882401920f31200c90511e006681e61803340a22400da028b6006d014430066807998040401b78031200db60189006cf0064803618030401488019200a2c00c90037e00c4801bd80924064001b1806040c4000e580204006fc01120036c0089001b30124819403201830006a80f020028e020d000b700268003780434000fc041a00066004d0002d00868001380d35e6009025ad4a0481ed5b20240f6a5f8120ab52fc01019a3cc0580c51e60280648f300e03147980500da1e60480cd0f3004066851006031423703018a0f30180c906540c06482881203341440301920a20080cd01980798480c903cc0c06281e60401b406601e602032403601441203240a203019201b00a201018a03300510901920288180c501440803680cc01440406480c800a2240628051020614021c9018a010e080c5006c240c480360a032401b01030a00a2480c50051140628028820324124001b12031400d850192062000d81030a0820006c9020a003628185001b0c064800d840324104000d82041412a03100018e42468005b20134002d1009a000dc810d0006c4086800254034400129060a00093804d000494046800246033400121021a0004c81cd000254026800126033400092009a0004881cd04a80c4000081091a0003c804d0001140a680007e04340003d029a00016810d000094086800046035406a00004209240001f009a0000e808d00006c066800032043400015041a00008808d00003c08680001c02340000d041b11600012d0310d4a0000c503d897e0000c50f3000096806c0b640006280c808dc00062832a000614064028800061406600c803cc000c280c80288000c280cc0190028800185019001e6000c503100144000c50190010e000c50310006c00185029000360010506280f40306000c60961418a00d0049800288018501a00630002d0030a0c50066000360091406a019000048018283140320073000090090a0c501e80000f0183418a024c0001b0124818c0000f01248254019800012030901a803400001807920950068020c0000302a4849401985420000092a0a00002830500001006280d4031000001818501a8092000002048a03500660248000004182825401990220d822880⟩
def w34 : NamedWitness := ⟨.typeQ,2,[4,14,15],[3,3,3,3],260926,[1834,1834,600,1834,0,0,510,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 18 323 0 0xb89380056491f89c002b24872cf0022b2438fb8001692191b80064c90086a002580868a0800ff2434503007f9219f22003fc90cf90c01fe4bcc1020395342888101ca9a0a24080ad0d00380404b0480e55401caa00035881ca8d5c130003662adc6000159156dc4000ac823ea60006cc51ecc0002b228f5880015904360000096121aca0004b09014b101a280008ac5024a1019f20000b4500c98817a000031410bb50004b0284a400002d2424b400016920d800000b4506a500005a280d80000d2243d11000268a1e76801080d0cb1001434280c3840caec005a8085b6800148042dab003328a16cc8005a8503ce400040080a320002004046e0007f8a01ea800a145008b8002a9280402006851401e6001ab8a00ee802092500708006ae2802f400357140156001ab8a009480246c50041400c2b2801c2008b01400bd002b50a004c8005a85001d4011602bcc0f00494356c87800cb9297e36010b4d0f31b00c56486f64800b4242d90c0315920a23c0070090051900a212004b0103cde00070481e6180658340a22400e79202886019609012a2001fe480799804f224110640036f000a50401b6c02001200da400d5c9006cf0041e080363000942401b0c012e1200a4401c6c900516008b04801bf008902400dec034b12006c602c309001cb005a84800df8006904006cc0586120abf50177c8000d500f53340051c0c881a0016e01aa2d000870082b680037810edb40018c01d05a000960316ed0003f03037680019807e5b4000b4014a1a00054012e6d00027053c36b52812072a256c8090395120beb312fc0901348a97e00817f8901ca903cc05004b0501ca903cc03804b051e6014072a687981205fe343cc0102ff1a14401808f0908dc0c0478483cc06023c2419503011e0a061a201440902860a0a20280034d01ab900a2018078850510080348280314c00d8900a20081ca8504ee10079848137c503cc14001a4801e0803cc0c0982281e604053914010a601e6020cb0240a20904d0120510280034502880c0a72281440401a4340a20104d01202884834d49014414001a480a20605392405102029c8a02880834d4500a2240a722805102040d14021c902860a010e081430501e11000d848012c5006c1801fe480360a06382401b0102069200a2481034500511801fe480288a05392401441020692052c2000d8904b10a006c2824d4500360c09422801b0401fe1407304001b020a9c140aba4000d9207d814006c5039b8a0036180e885001b041a6a2839514072a200e54300063911f70a0016c81e18d000b4c033d68005a20786340024500e11a000dc8242cd0006d407466800362090b34096060002520e3e140012503339a00091815a0d05ae1800090803985057da01096300009902450a0004a82f1ad00024c1924680012406ff342446a0001220f4734157ea03e0100002042a8468000f20024b400045008f1a0001e80478d0000d40258680005a06fd3400029007f9a0001281bf4d0000841f38480e54c00007c00ca480003a0565340001b03185a0000c81f38d0000541d5868000220519340000f03d79a0000701068d00c09800006869589032c1911600003c85007f9809fa21a9400047d8ab640001f70903fe1810f7212fc0002f68a05a4303cc00021592025e202d900027c8a1440000168908dc001160483cc00005a04195000458120b19201440000960a0cce200f30003e68a0a92200a20000d98a030e301128400a20008f91403cc002ac9206bf200d7e2005100012c040ba24004380020d1414a8401e44400360000b40817b48001b000b0c282afd40c10a00f5330c6ca2000c608076043042a01ca8c001440337428019d40041a00824b0002d00da68a157a50001b005f68a08bd50005a80002401e7b1431aaa00de4c0002406c962829514093ea00003c075e8d08462800f44013fc60000d8155a2400054019c9205b1400ba66000078134b241f74a00f10c00009023e84822f54000060266a484a2940162a0063c300000c146c120e4350030c8000012548c140000601681200ff3018e8400000a03b1140258a00258800001009462817b5403f6900000181f78502f6a800ff300fc440000040d15140bdaa058d8800000420242854454036619721c20c8aa20e0800⟩
def w35 : NamedWitness := ⟨.typeQ,2,[4,15,15],[3,3,3,3],4532,[43,43,18,43,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 251 0 0x18f60002157127001248fc4e002495b8c00048ab6e20009147b30001228f58800245004405e8000401004205da8004015b3440074a1e88801d1432c4001d286576007250b6ac0184a16cc8015940f390081280a5600f45014640204a023700091401e60036280384000e5005e800d8200ab000394012900192801c200d05002f40080a003a8034156c86c01d48798d808090f30f014921bd98029242d924028485b218048903cc30205202892024240510c081480951001c9006d200c9200d8c01b240148803248028b006c90037b00652006c6031240072c0134800d980c490014707cea0016e00654000fc1f3a800198018d000270c66ad4a0482b156c8090564a5f81215854bf00415923cc03827947980503d48f300602490f3024158a1e602809243cc0301228798020ac50a200c064a11b8180ca41e6030194832a06032504f402881209e5051014074a056805100c090a0a201012141440108c2827a00f30907a281e60a03a5012401e60607a503cc0813ca0798085b940a20908c281440a03a502880c13ca05101012140a20108c480a21216e9014414074a02881827940510204f480a20216e904f400511200e500a2040f52010e481ea4021c103d4815a001b0902b280360a09e9006c040f4a00a2481ea40144504f280288207a50564001b120f4500361c0112006c28399400d830484801b0216e5001b242dd20036380224006c50732800d860905001b042dd215940ac8000c72158d000b642b0a0016981214002d10ac28004920c2500091425ca00120830d4001b90db280036a0ca50006c436ca0009488f940012700f680024a152500048c214a0009088f9406a80004c920940009701e280012a272500024c500a00049051146828041000024426ca15940ac8000102158d00011422120001e8442400039012480006a09090000c404920001688da4000290a5480004a23750000846e520000f854a40001d143480003623e90000646e52175000005460d2011400004444d207b000003c395200007042240000d23d4c458000729071435280014655b2000204a18284bf000350a09c80f300003ca16c8002b1413d011b8000c94195000684817a014400064284d200f3000612840a00a2000122840a00510007a2807980064506140051000ba50124004380088505d4001b0011850244000d800ba5081a09c402f9800318132844728088c001440650a051003260005a036a514ba00036008650a0a0002402645156a03d4012d8000480f894206827100be60000f076c1155a009300006c18d4830c00003c1ae485950000240dc4837500e600000c095a46568103000c60000183d490b7a009400658000048a8a400006036284620000050682809500000404f4827d012100000184414186807a800000835ca0c340f840000021b45138a0343227513dc4⟩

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

theorem leaf_shape : (leafWitnesses.all fun q => decide (q.kind = .typeQ) && (q.special == 2) &&
    (q.floors == [3, 3, 3, 3])) = true := by decide +kernel

theorem leaf_names : leafWitnesses.map (fun q => q.names) =
    [[4,4,4],[4,4,5],[4,4,6],[4,4,7],[4,4,12],[4,4,13],[4,4,14],[4,4,15],[4,5,5],[4,5,6],[4,5,7],[4,5,12],[4,5,13],[4,5,14],[4,5,15],[4,6,6],[4,6,7],[4,6,12],[4,6,13],[4,6,14],[4,6,15],[4,7,7],[4,7,12],[4,7,13],[4,7,14],[4,7,15],[4,12,12],[4,12,13],[4,12,14],[4,12,15],[4,13,13],[4,13,14],[4,13,15],[4,14,14],[4,14,15],[4,15,15]] := by rfl

set_option synthInstance.maxSize 100000 in
theorem leaf_cover : ∀ a < 16, Nat.testBit a 2 = true → ∀ b < 16, Nat.testBit b 2 = true → ∀ c < 16, Nat.testBit c 2 = true → a ≤ b → b ≤ c → a = 4 → 
    [a, b, c] ∈ ([[4,4,4],[4,4,5],[4,4,6],[4,4,7],[4,4,12],[4,4,13],[4,4,14],[4,4,15],[4,5,5],[4,5,6],[4,5,7],[4,5,12],[4,5,13],[4,5,14],[4,5,15],[4,6,6],[4,6,7],[4,6,12],[4,6,13],[4,6,14],[4,6,15],[4,7,7],[4,7,12],[4,7,13],[4,7,14],[4,7,15],[4,12,12],[4,12,13],[4,12,14],[4,12,15],[4,13,13],[4,13,14],[4,13,15],[4,14,14],[4,14,15],[4,15,15]] : List (List ℕ)) := by decide +kernel

theorem leaf_edges : ∀ x y : Fin 5, (y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)) =
    (Kernel.edgesOf .typeQ).contains (x.1, y.1) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem leaf_main : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
  unfold OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H3_R1.H1
  intro b e5 cs hcs hmono hsh cE okP
  let cN : ℕ → ℕ := fun a => cs ↑a
  have hcN : ∀ a : Fin 3, cN a.1 = cs a := fun a => congrArg cs (Fin.ext (Nat.mod_eq_of_lt a.2))
  have hmem := leaf_cover (cs 0) (hcs 0).1 (hcs 0).2 (cs 1) (hcs 1).1 (hcs 1).2 (cs 2) (hcs 2).1 (hcs 2).2 (hmono (by decide : (0 : Fin 3) ≤ 1)) (hmono (by decide : (1 : Fin 3) ≤ 2)) hsh
  rw [← leaf_names, List.mem_map] at hmem
  obtain ⟨q, hq, hnm⟩ := hmem
  have hsh' := List.all_eq_true.1 leaf_shape q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsh'
  obtain ⟨⟨hK, hS⟩, hF⟩ := hsh'
  have C : Ctx 3 2 q cN := by
    refine ⟨by decide, by decide, by rw [hnm]; rfl, hS, ?_, fun a _ => (hcs (Fin.ofNat 3 a)).1⟩
    rw [hnm]
    intro a ha
    interval_cases a <;> rfl
  have he : ∀ x y : Fin 5, e5 x y = (Kernel.edgesOf q.kind).contains (x.1, y.1) := by
    rw [hK]; exact leaf_edges
  have hfl : ∀ r < 4, q.floors[r]?.getD 0 = (fun r : ℕ => 3) r := by rw [hF]; decide
  have hok (j : Fin 7) (r : Fin 5) : okN 3 2 cN j.1 r.1 ↔ okP j r := by
    unfold okP okN cN b
    split_ifs <;> simp
  refine ⟨wF 3 2 q cN, ?_, ?_, ?_⟩
  · intro x y h
    have h : (Kernel.edgesOf q.kind).contains (x.1, y.1) = false := by rw [← he]; simpa using h
    unfold wF; rw [if_pos y.2, h]; rfl
  · intro r j h
    unfold wF
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    rw [if_neg (fun a => h ((hok j r).1 a))]
  · intro X hsupp h0 T0 T2
    have hX : ∀ u, X u ≠ 0 → Val 2 u := fun u hu => val_of (fun h => hu (hsupp u h)) (by decide) (by decide)
    have hd : ∀ (u : Fin 7 → Fin 20) (j : Fin 7), dd (k := 3) 2 cN (fun r : ℕ => 3) u j =
        if j.1 < 3 then 1 else 3 -
          #{a | b (cs a) (j.1 - 3)} - #{m : Fin 7 | 3 ≤ m.1 ∧ u m ≠ 0} := by
      intro u j; unfold dd; simp only [hcN]; rfl
    have T0' : ∀ (u : Fin 7 → Fin 20) (j : Fin 7), j.1 ≠ 3 + 2 → u j = 0 → #{i | u i ≠ 0} < 4 →
        0 < dd (k := 3) 2 cN (fun r : ℕ => 3) u j → dd (k := 3) 2 cN (fun r : ℕ => 3) u j * X u ≤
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

theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H3_R1.H1 := OMA.NB.leaf_main
