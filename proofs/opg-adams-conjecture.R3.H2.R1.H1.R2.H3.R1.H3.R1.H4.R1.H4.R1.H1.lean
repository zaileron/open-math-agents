import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-! # Named LP leaf Q3_3.1: 36 checked witnesses. -/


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

def w0 : NamedWitness := ⟨.typeQ,3,[8,8,8],[3,3,3,3],1010262,[6558,3792,1632,4164,0,0,0,0,0,0,498,498,498,0,0,0],unpack 19 476 0 0xb49000079e26d1d4001e785b34c00079e26ccc4001e781b1d20002bb26c6dc000aec9b0c40001c226c2a40007081b08e0007ad26c1cc001eb49af4a0002bb16bcbc000aec1ae3c0001c216b8840007089ae060007ad26b7ac001eb49abb400037526ae64000dd41a92c00037506a444000dd41a6a400079e169a24001e785a41c00079e169004001e785a2a20002bb168a1c000aec9a1940001c20685e40007089a15e0007ad16850c001eb45a01a0002bb267ffc000aec59f0c0001c2267bc400070899ed60007ad167aec001eb459c840003750671a4000dd4599fc000375166784000dd45977400079e065d64001e781963000079e065854001e781001bc8001bc493720001dd064d5c000aec192640001c20649240007089922e0007ad06484c001eb4190ea0002bb06433c000aec98fdc0001c2263f04000708901d6448fa6000054063e2c001eb418d540003750634e4000dd418acc000375062ac4000dd4175120001c215d3dc000708573ce0001c205cecc0007089728a0001c225c9bc000708171460001c215c4ac000708164d40001c20592e40007081624c0001c22588c4000708955a40001c22556240007089556e00038425554c000e105531c0001c2054c04000708552e6000384054b2c000e10938520001c224e0dc0007085370e0001c214dbcc000708935ca0001c224d6bc000708934860001c214d1ac000708528140001c2149fe40007089258c0001c20495c4000708118e40001c2246324000708118ae00038404624c000e101165c0001c21459040007081162600038404582c000e109a3560005d6368d4600114cda34d000453368d22000b40d956a0005d636559600114cd9561000453365572000b40d7344c0003036c9d6001758db27520045336c9d300114cdb2746002d0365a76001758d969d200453365a7300114cd969c6002d036cee0801758db3b818045336cee040114cdb3b80802d0369730801758da5cc18045336973040114cda5cc0802d036c4c0000dd49020704afec0000c006baa0000dd490138c8ad640004ad168800000dd45003004a0bc00081c067de0000dd459e34000990164b40000dd4101d708918c000180064120000dd41012b48012b448f0400003604087c11e0f0000180100480876f80007bc04087c21d6d000018056f600007e315b87000227416cd80007e325ae500022749002d0863fc00072f1585d000225c15eec00089d157190002274154cc000d8905491000362495100000d89140390313ef0005e0854e78000cd51534d000697813b7c0008dc04e8e0002370938f40008dc24ca80001f8c5315c00089d24c060001f8c52ed400089d049cf0001f8c124b40008970405a63088b0000bdc91fa400089d24603000335451584000d89145100003354512fc001a5e0446e000335491074001a5e069fa0002ad81a7cd000780069ec80011b81a7970003fda69df00011b89a72b0000f30662e0002ad81989d0007800662080011b8598670003fd8661300011b8197fb0000f316262000236a9896d000780262548000a4a589370003fd962470000a4a988cb0000f305abc800478256ad7000934a56d5800144714c92000f9c2531dc00181254c5c0000121530980052b694c0b000a2314b8c80014dc12e17000934847c740004e091ecc0000e1447ac400038411e7b0000db143f48001da090fb7000604843d9800288c50f4b000a2304006c2039600014c450e3d00059d04345000167450cf900059d04006c502f400014c490bb500059d1405312005311025200003f61014c44092d0002a30424480021f61085500005b840531201b00000a8c506a50007d42410e00001b15041d00006c241008003030903450001d8840bd00005f5502d900017d0406c00001b01019500006c165fe30007e0d97f44001f8365fb6001a5ed97eb400552465f9b000120d97e48009afb65f89001759188c8c001f846231a0007e0d88bd800697b622ed001548d88b6c000483622d20026bed88b24005d635e6630052a51077d106a68c0140d35a96d000eb315b38c024e7440c6341302300b92ed4bfb400453452fc9000f78d2d9b4003acb43d23000f78d0f3b400453443cc9000f7910a26c00391d423d3002c52d079ec00391d414a30005bf502893403e4c007b4b4140d5003c3002c53104339400bac00b14c40e5fd002130041171028db4004ec01045c69c478007e0da711b001f8369c4480065ada710f00552469c40c03f90d88b21001f83622c78007e1188b1200196b622c3c01549188b0300fe434152141e607804338d061f306a51e024db35a943c00eb2d6a50300a0e44215a416c87804338d0748904bf1e02fceb52fc3c0114d14bf0300dec34b643c00eb2d2d90300a0e443cc78037b0d0f30f00453343cc0c037b110a20900391d404ffd02377802c52d0798900391d414478015bb5036c7403cde00427b4033f500367802c53100a3e00b14c4033f5001b7802a6110037e009ae469c40a00072da71024001cb69c405015491a710080ac8369c40101758d97e02c001cb65f80900072d97e0140552465f80202b20d97e00405d634158141e600904338d0747106a502424db35a940500eb310808f05b202410ce341ad7c12fc090c9e4d4bf0140453352fc0100f78d2d901403acc43cc0900f78d0f30140453443cc0100f78d0a200c0391d42370902c52d07980c0391d414409015bb503ba1403cc2402f134033f500360902c53100a2240ab94401b0903bfb100362409ae44046e300eaf129c40002be01011b8c03abc897e0000af8040292b00eaf2222c0003abc500768c79800001f82403123013f520061e11a940003a74106ae08042d845b20000d890400b44003fdb01d94201d94112fc000765013cc00005ac240ffc200f6c10b640003db01062dc80156041e60001ae804056130166b202a87103cc00059ac10579040dec000a500415e42032a000294010294080b640015e4142880000174d00e2ec00a5c803258408dc000297041e600002e8505790806540002f71407cb200fc9101440003f241054a88054a8403cc00152a0410ec100a200059c4105790805790401440013b60402dc1004a40056e8100b708010e0015ba04050a2003cc004e3050265f4010e1000750800750400a200011d04021c0038341005d74006c00024f040bee5000d8003475102e348001b001432146678502a0c400063017508d0016800b73340051002dccd000fc0001e44002d001fc0d0006c002fb340009002b34d0002100b73348afc502a0c40000780ee98d0001b00b733400054000791002d100000f0073c340002400becd0000300acd34022e400000b02514d008b900000280945348bbc502a0c40000090ee98d00001c001e440000501fc0d00000c02fb340000102b34d0495cca9fc88ac2a84acba80⟩
def w1 : NamedWitness := ⟨.typeQ,3,[8,8,9],[3,3,3,3],11222304,[50256,25584,12336,16800,0,0,0,1920,0,0,7152,7152,0,0,0,0,0],unpack 23 356 0 0x2d2400005ac01b47500016b016cd300005ac01b33100016b00690700004e001a40100013800685780000e405a1430000390167b580000e4019ebb00003900658c00004e001961500013800648b80000e40192130000390063e980000e4018f8b0000390068d58001bb401a353c006510068d460013e601a34f4006828068d34000d6e01a34ac002bf8068d220005a001a3464000cc00655a8001bb4019567c0065100655960013e60195634006828065584000d6e01955ec002bf80655720005a001955a4000cc005d22300067805b2758001fb026c9d300220e09b27490049c826c9d1800b9a09969d8001fb0265a7480220e09969cf004698265a71800b9a09799aa00391845a9aa801a31d10a3aa0052f85423da8022c215b3b82001fb026cee040220e09b3b80c0469826cee02015a509b3b80402fe82697308007ec09a5cc180883826973050120309a5cc0802e6825e663900e46116a68e40f7744428e39014be1508f4e4039a254000e71282f00007554100048089e34000159014010fb1246300003504100048088f04000159004010f511e0f0000126c176f80001e3c05d6d000078f056f6000026ac05b36000002a056b940000780258ff000079e01617400004f8057bb00001740154cc0000db005491000036c01005bb08002790451000000b6404048d820005ac113ef000022b014e7800001e004057a82134d00004ce013b7c000159014e8e000078f0538f40001e3c04ca8000002a09301800000a824bb500001e009273c00000a80492d000013e05180c000216024561000036c05144000019e0244bf0001ab80911b800001e02441d0001ab80198b800025f826619c0004260197fb00002a006262000097e058937000109816232c0000a8096af20000e2e153248000a39814c260003330047ac40002ee090fd2000160844252000085c81092d0000a20241b000002880506a50000a20140bd00000319502d900000c65406c000007e1597f8c000264465fd10010500597eb4002130465f9b000f1e0597e480030d8365f89003a200188c8c00026446231a0010500188bb40021304622db000f1e0d88b480030d81622c9003a20050065a100188a0c6a68c00e1f005a96d00003f115b38c0023ac4407fa440012183130230024fc054bf240053a044b66d00007e010f3240053a04428e3002bfe1501eae1400c450c03eb20408f4c0057fc0414a3001f6e1502a271403e4c008aa804062285003c3000c451100c0c1400bac0018fc440622850021300063f11004ec002508569c43c0017a0988b21000ee824013384222c7801b4e0988b1200264c4622c3c015e11188b0600dfe024013384222c0c0204c0d7981e0044944403b79400a32031a947803fbb896a50f0023ac456c878023b811026041005cd00c4bf1e000ba0252fc3c006ea114bf030009fc440135040b643c0082e090f31e0009fc443cc3c006ea110f3030009fc4437b24000cc150b65e000d14542d90c00345150a21e00850fd428824006d21502902f408dde005808342370c006741507989001b48541447801a0ef5038311403cde0043ef340a32050036780160211025ce1400a3e0042f0440a3205001b78012841101011140037e007fe04427e1050006a807e3011a7101400174465f80b003ba0d004ce1097e02406d38265f805015811197e00c05ec8365f80200a0b11010c81097e0040216035e600901a8b110145210028c80c6a502413a5825a94050088b115b202408e2c44099904012480312fc09027e4094bf01401a28452fc010027f1100474102d9014020b8243cc090027f110f301401a28443cc010027f110dec0c007c82432a0900345150ca80400dc8542880901969350a200c01bfc540880fd023709016020d07980c01bfc54144090223035038311403cc2400681340a32050036090160211020881400a22405808440a3205001b090128411010111400362407fe04427e10500063907e3011002f71000b940c005640897e000080280400bdc4002e5030015902222c000200a05002160c007b6080171c046a5000078480401dd04002a7820080a0116c80000d0201001141000fba0c00c18080379e044bf0000db780403270300355810b64000250801002160c0343e041e60000417004018004005e683007b302009420103cc0002508010dec00013c804020d02032a00027000100834080b640009c00140175230060782023700001b78106540007ea80402604501440001ff801009e408027c00403cc000a06804024a8200a200029d00100b640c027000401440009d6804013805004a400061211010e00065880403cc0019620500d8000145e44044be5001da0400181820026101002880009840100870000f480401b00011c295019441401507900037e0400360000df8040126050006c0013f8050a854140bf94100018c0126783402f884009cd830005a0006a20100be210027360c00144001a881401f2040002d001b1e0d0006c001adc3406d984000090013650d0942c140906fd00b9be0c0001e0ebd28240006c018f60d00168100000f0030483400024003360d00003003940440000a018f60d0a6f814080ba500b9be0c000024ebd282400438400000500c990d00000c00cd834004384000001013e30d0466b0c4e762088622b4486b6ec0⟩
def w2 : NamedWitness := ⟨.typeQ,3,[8,8,10],[3,3,3,3],345036,[2064,1320,408,1032,0,0,0,0,0,0,72,72,0,0,0,0,0],unpack 18 516 0 0xb1d20002704d8db80013826c2380009c12004822c1cc00078035e940004e09af2f0002704801208ae060001e02d6f5800138269a9000066034d120003301a41c0001e00d2008000f0068a880004803450e0002401a1940000d80d0bc80006c040210450af0000c006850c000e40b403400024059fff0001200cf8600006c167bc400036033dac00072059ebb0003902cbba0000cc065d6400066032c600003c0196150001e00c9b9000090064d5c000480324c80001b0192490000d82c9170001c806484c000e40321d4000240190cf0001200c7ee00006c063f0400036031f4c00072018f8b0003900ba8900006c05d3dc0003612e79c0001b0173b30000d84b94500006c25c9bc0003612e28c0001b09712b0000d84b26a00006c1592e40003612c4980001b0962310000d80aad200006c2556240003612aadc000360155530001b00a98e00006c054c040003602a5cc000360552cb0001b009c2900006c04e0dc00036026e1c0001b0136f30000d809ae500006c04d6bc0003602690c0001b01346b0000d80940a00006c049fe400036024b180001b0125710000d808c7200006c1463240003602315c000360118930001b028b2e00006c14590400036022c4c0003601160b0001b00d1ab0000d8368d46000b41b469a0005a0da3488003f06cab50000d8365596000b41b2ac20005a0d955c8003f06803c045c10c001e008f9ae0008706c9d6000121b58424003c0da9992001e06cb4ec0006c365a748005a1b2d39800090d969c6000d86c465200036362327800bc5b1193000048d88c920045c6b535500546356cea800211a9815400330d00f2a00a8ca805e50031254021a801142b6770400090dac201801e06d4cc0c00f0369730800361b4b983002d0da5cc1000486d2e604006c365fe38001b1b2ff1b004e6d97f8d000246cbfc64022e35a9a3902a31a9811c80330d00f0e40a8ca805d720582540213901142b41780005d059e340002e82c8c6000174063c10000ba0af078000900176f80002e80bada00017415bd800018c02dc3800030056cd80002a02b5ca0000c0158ff0000a802c2e800054055eec0001802ae320000c01553300014402a488000a20101f808a2000001801015c189f78000d2054e780005104a69a00060024edf0000a80a74700005d0138f40002e86995000015004c570000600a603000054052ed40001800939e0001500492d0000a80a445800030091fa400018048c0600028804561000144022880000a20912fc000c00288dc0002880441d0003000a0054129fa000054034f9a0009181a7970005824801f8898b80005340cc4e8001c2066208000ea0330ce0009841984c0002e80cc0b000174165fec0003c02007e2226200014d0b12da000708589520003a82c49b800261162470000ba0b11cc0005d0988cb0000f00802288011408d5e40008a0100d510d5ae00093c15ba70000ba4adab000180256cec0002a02002d113320000180200f791324800282c298ee000cb414c5c0002404a61300077d15302c00192025c640007e092e170007f208f7380005d247b3000012123cf600015010fd20005e8087db80032d143d980023a021e96000c9090e3d000054a867c80004e142ed4000270a12900006605092d0001ec484890000a2141fa400015020d800001e0506a50001ec08201000108540a8c00033132fdb0008a0d97eb4005f46cbf24000de365f890009c1b117b0008a0d88bb4005f46c45a4000de3622c90009c1a04ce3001f82353460039c05a99a0019e1ad4c8800cf0d6a5b4003606b52a40015035a949001441a03ae416ce3001459ab656800be8d005a209811802a18d4c068008286a602200414340a44625fda00024052fdb001ce1a97e9000330d4bf2400eac696d340033c34b6910019e1a5b368006c0d2d948002a0696c92002883479ad0017d1a1e8d001050d0f444008286879da00534343cdb001ce1a1e69000330d0f32400eac6812a940a38c00294685136000cc540834a047a600294341e7b000662a04925014a30003f1a044a500f93000e41a051d800061500f0c009fca806e40005454032a000662a0003500306001b00a01535002eb002700201098014b9500828000c0a80402000605401b9000062a00bd000a05500558006d0a80ac9400c020024c10013b0012602003f0002d1500cc194e224008f49a710f001566d388600042340330653883003f0269c40c01021b1163c00360d88b12001056c4587801d73622c2400b11b1160c00a98d88b03008f46bcc0f0005445e603c00679a060031a947803d812d4a1e0096cd6a50300744681f4505b21e001984ad9078017d352fc7806499a97e3600798d4bf0f006126a5f818058834f303c00679a5b23c00630d2d90f004b6696c81803a2347983c00be9a1e63c01620d0f31b003cc68798780309343cc0c02c41a077d502887801b91a14412003c150385a811bbc01b90d07989001e0a81f5d40511e005ac68186d403cde013b06806cf00600540366c00092a045c50028f8011a1200dbc017b95022e28006fc005111073e280035405730d00cc194e203006fc9a71014015c6d388080042340330653880403f0269c40101a41b2fc0480360d97e01800876cbf00a01da365f803006c1b2fc0100a98d97e0040b7c6bcc012004845e600500691a060031a9409028812d4a0280978d6a500409cc681f2d05b202400904ad900a0180352fc0a00f31a97e0483240d4bf01406186a5f80206cc34f300500691a5b20480408d2d901404bc696c80204e6347980500c01a1e60500798d0f30240d98687980a030c343cc0103661a0783502880901b91a14401803c150388a811b8481b90d07980c01e0a81f75405102409f0681885403cc2413b06806c140012540360903002a045c5002889011a1200d84817b95022e28006c4805111073e280031c85730d0150180408225f80000b40202a03008104445800016815e6000002a1a019e30024040171046a50000660080180c039c10047d116c80001ff82038d300e40401db844bf0000ee809e600000a8240258600c3080240085b20000db0100a818045c20097820f300004bc0405e8600d5080456081e60002cd010078280054300558206f60002ac040060600e4080ca80008280800c0c01c81016c8001050500901811b8001020901e6100ca80009f0100e4280108101440002a602007e300930401650403cc000b280811a080288000af8080870c01621004e0100510002700201102004380026c0201102003cc0026c0a02705002e880085880066080144000330100870006c0080360000875404e0a00f7900036000b584811f04001b0006980847d1407742018543000630396002002d001e40d0014400f20680af8c000fc0035428005a00624340da06000360024c140012000302200cc400009004f21a0108400008400661a0f545041f48052b0c0001e0e5804801e100001b007f068000a80210240003c01b81a00012005c0d0000300860680421000002c01986801e1000002807f0683d21410832000004852b0d00001c0420480000a0370340000300b81a00000810c0d03511901882228002284d00⟩
def w3 : NamedWitness := ⟨.typeQ,3,[8,8,11],[3,3,3,3],290214,[2064,1200,432,984,0,0,0,246,0,0,0,0,0,0,0,0,0,0],unpack 18 384 0 0xa41c0001500d2008000a80685780006a8b428600035459ed60001aa0cf5d8000d50658c0000540b2c2a0002a01922e0001aa0c9098000d5063e980006a831f160003541a35600033c0cab500019e06c9d30003d932d3b0001ec9969d2008104cb4e780030265a7180055923e3dc004509037520d4d5401170d0a3aa00258a807950020456cee04003d934b984001ec9a5cc1808104d2e60a003026973020055934fd03802ac9a7cd1c015649ebe92006c240dd48353472045c3428e3900962a01e1c808115a0bc00001e0cf1a00007b26463000007931e080001ec1783c0001320bb7c00002d05d6d0000168adec00007ce163fc0002a64af7600007e2553300009912a488000450951000004bf4a7de0004652534d0001ce02003620edf0000780a74700002e8938f40001744995000003f14c06000046925da80000849180c0001ec48ac2000114244bf0001ce0220e8000e709a7cd0001560cc5c00022b06619c00048d313100008ac589370001234803ba86af20003d82b56b800187a53248002220a98ee0000d254c260007fb0a6058000a394b8c800088925c2e00061e51eb1000021488040000b5843f4800129c21f6e0000d210f660003a8087a58000a384014a400390409480001c80849680005d0401382042a80009c041b000002e920d4a000174902a3000072280600801b00001560cbf6c0018614080a24bf5a00550865f89006384b117b000618101ce0911768016e6188b24018e1281207001b6d8069a91a9a3000d2c200f4c1a96d0041102075041a9490029f4a01f24000ba22d9c60005d056cad001646208a94011eb6007ec44c08c000060a6034000e1353011000709a0486400a98225fda00397852fdb002388a97e9000259103a8e097e480482452d9b40122d296c9200c8e8479ad00164621e8d000384d0f444001c2680f1f00f3b4013446879b600471343cd20004b1a03e2c03cc900abc0219548000f150b66400078a851c6002d354289b0001bea009ad003002047a60018004238b0003aaa11bc8000b55079ec0006fa832d6000cad403c3001b6ea01cb00001f500ca80000fa8042600169d4020a000b12a01008005895006e40039ca802f400007d69c448001f9311642002a0988b1e007d44c4587802492622c3000541b1161200360988b0600bfd4c4581803ea34057f801680c6a51e00e9d4b528d803ea25a943c025092d4a0c007da96a503007d44ad90f00588256c83c00c0220570401650625f8f0068d252fc6c03e11a97e1e0188494bf0300f84696c8f003ea24b646c01f5125b21e01284d2d906003ed896c81803ea347983c00c01202a3303cc78028f921e63601f08d0f30f00c426815a300f303004b3485b2180097d42887800afaa1441200361501bce80588302377800361211b8600151507989001b0a832a18005454144780085aa0a21200061503cde00de0a8144480018540b40a006cf000d8440840a000f1000a3e003d84816814006de001b088028b0006c5400df8029a2a1491500fc08000d50099034004080036ab4e203000fc997e02c01504cbf01203ea265f8050124932fc02002a0d97e00c01b04cbf0040408265f80101f51ad4a0500fa8901196005a031a94090621d2d4a028128496a500407d44ad90120588256c80500c02297e0501f08d0283a00999312fc0904429297e028188494bf0040f84696c81403ea24b640901f5125b2028128492d900407d468f300a0180243cc0a03e11a1e60481f08d0f30140c42487980207c23432a01004bea1440480cf750a200c01b0a8101b402c41811b84801b0908dc0400a8a83cc0600d85419501002a2a0a20480ba7505100c0030a81bc1403cc24077a68144060018540b40a006c1200d8440840a000f1000a22403d84803612060c540144600476a00a21003eb5021028006c4808a090a48a807e0400063904c81a001f9001b55016b192fc00014289016b1911600014289005598052e20005423528000492040342801eb4800d808b6400006c010036200367b01b39400f2444bf0000792080bc4c2d90000f484801390009858089d20048920f3000004e04009c80161ac0f3000265b4865400069f242d900034f92001e5004206046e0002a314082e4032a0000d8040483a028800038d240156a013f880222080798001110103e89005100000fc5025098062d20040e200a20002070400f68001c88010e00027c0801ed000391001e60004f8500d800023aa8103f400fda00144000ee89006c000633a81123401cb20006c00169890123100036000558110dea80c514019bc61c71040018c0e3880806790052098002d0000d8100cf200a413000510001b0a00ab40002d003f79a00d83005fa2000360097b040012000c0e2018040168060104440002400822082e69405d1a00003c04e30d00afa000036018d8d0001500984480007806513405106000048023a240ee8600001800422402be80000140636341734a03d8100000242718680000e04c2240000503289a0000180e94d030f180000080bb89071899954220a4042165f00⟩
def w4 : NamedWitness := ⟨.typeQ,3,[8,8,12],[3,3,3,3],365118,[2544,1416,600,1200,0,0,0,0,0,0,72,72,0,0,0,0,0],unpack 18 582 0 0x2d240000720b68ea0003901b34c0001c80d9988000e406c238000960360e60004b01ae060002580d6f580012c069a90000960b4d120004b05a66e0000482d329800024169070000840348020004201a3290000482d151000024168a1c000120b42bc0005405a1430002a02d05080002416806800012033ffe00009019ed60002a02cf5d800150165dd000096032eb20004b01973e0000480cb918000240658c000084032c2a000420193f90000480c9b9000024064d5c000120b245c000540192130002a00c8b88000240643a80001203219e00009098fa60002a00c7c580015005a790000960ad3920004b055ab40002584ad4c80012c14b490000960a5a120004b051df400025848eec80012c268d580006c1b46a30006c0da34d0003606d1a44002883655a80006c1b2acb0006c0d95610003606caae40028835ad030004b2210db8001841b2758000d86d93a90006c36c9d30007e1b64e8c003f0d969d8001506cb4e60002434215b800331216fc8000d8d0b7de0006c685bec0007e342df48003f1a11ed401548d03e6a0027c680795005524402f2800662367704001b0db3b81800d86d9dc0800fc36cee02007e1b4b984002a0da5cc100048686607000363433036001b1a1981a001f8d0cc0c800fc6847a720552340f939009f1a01e1c81549100bae402be8d8980000a2240294257f600018c04042a4008704ad6400004a0d1000000840401084505e000234067de0000120200ec2000e424f1a00031c064b40000420a00842246300011a0b2090000090100d7100168123c10000b202edf0000ae0175b40005702b7b00001c81400906370e00011405b360000e402d7280005701000610c7f80008a0161740008ac0af760001c8057190000ae12ac200003d81015c1000121153300015c02a4880016089017408a200000a6810349109f78000df010096189cf0000720900dc18057e2134d000025027470000ae0538f4000570099500001c814c570000ae12603000072052ed40002b80939e0001c80492d00022b0a445800057051fa40002b868c060002f4145610002c10a02e8105100000060206b4104bf000066022370000bd011074000f002d3f4000234069f34000ff034f2e0007f8101951131700004b01006911313a0005d01988200048c0cc3380026a26613000123033062000048198160003600cbfd800018040654444c400012c1625b4001230b12a4000918589370004d40c48e000246062404000090311cc0006c0588cb00003008131486af200001e2b56b800456253320000210a055b213248000408a98ee000ca894c5c0000cc280cc104c260008942a60580030c04b8c8000ff0a5c2e00115810fd20005d0087db80032a243e7000012021ecc00121850f4b000618087548000499402b84072c0001bc04031440062840e3d000338080d9880d1400003c2867c8002880406cc405e800001e142ed4001440a0177202520000de02015c2024b4000de021224000390507e900033048360000180141a940018c0208700005461041d0000a8082010003b2940e58000cb4a06f600065a102f40000ed4816c80020ea40a8c000dd4a03600005d0501950000a80cbfa20010e34018484bf5a00040365f9b0003f1b2fc9000ac8d97e24002288c46340010e3622ed000811b116d8001f8d88b48005646c45920011444093683ccc600474340afe8353460088e35a99a0003f1ad4c88001f916a5b4003cc6b529200084440e1082d9c6004d1356cad000661a0555413023004921a980d000ab114c044005588a5fda002b2352fc9001591a5b4d0001f912da44000fc896cda001e634b64900042223cd680033110f46800558887a22002ac443ced001591a1e64800ac910caec00078685b560003c34003ca051c60047434289b0001e1a0899b0026e2047a6003800423820002b1a11bc801188d079ec001e0683354000ee3419a10007a1a0cac800dd8d0528c00b6a6828b6001b6340f93005029a07ae800778d03d2c0003c681e720067234041b601476001e504053d001651a02958007f8d0146400ce46807e0400f0c0033c080774000f64403b10007b2201b4800071100ca800802080937000c18004a20805d6000afc402910004422013b0003e11009b4001f088045c001984402250006f22010980030d1006e4000808802f40018ec401560018222000540013b000820200708002b11001f8000748800ea000ac469c47800541b4e23600120da7112001748d3887800ba369c42400331b4e20c00ac8da710300a506c458f000d83622c48008a1b1161e004e0d88b09001c86c45830031e3622c0c02dc1a076841e607802e21a084c41a9478067e1ad4a1e00750d6a503009c08832a105b21e00b886ad9078009644171c825f8f00f1e352fc6c00f32297e1e009a914bf0300d8c696c8f0015c44b643c00ea1a5b20601380d1e60f0012c88798f006c6343cc6c00f3221e61e009a910f30300d8c686f63002923437b0c00301a16c86001f8d0a21e003d8a8054140a209002a0481008c08dde00de24846ed800a4342372400191a11b8600350d00a8280f31200540906543000f068042140511e002d06828848009c240f37803c61a0511200271500ba280402400367800661201b36000e1100d830007c88051f004684402e8a0036f004564401b6c00132200d86000b110037e007808842610001aa034806800b1000183400528000c1a0028e00060d000d200198680067800cc34002dc00661a0008400330d0003f00198680013800cc369c40a00241b4e204802a0da7101801ec6d3880a00ba369c403008a1a01ec429c40200631b4e200819f8d97e02401b06cbf00c0150365f805009c1b2fc0180648d97e008063c680ed1097e00406b468159107980240b8868213106a502419f86b5280a01d435a9401031b1a0a80416c80902e21ab64028025914bf02803cc8823a104bf0241ec06a5f80a026a452fc01040e225b20480828d2d901403a8696c80206364479805004b221e6050079910f30241038687980a026a443cc01040e1a1bd8100828d0dec0400cc6865402007e342880901f82a0150502880300961211b8500290d02011811b84812a0908dc0c00406846e0200d43402a0a03cc06012c2419501003f1a03de501440900409a0a201801e09008a280798481fc8d02880c00f04806c14003e4402e8a01009000d824024c4806c020012440804800511201262401b0a00162200d84814f5100362407da88426100018e434806800b52001834005a2000c1a002d080060d000b68019868005b200cc34002d100661a0004d00330d0002640198680012200cc34021c800a80c0114094e200008a01006620047a325f80000b40200cc4008f46445800016815e6000006002026a300c60435280004c80400d8800ff08035a08b640001cb01014720049e300ae0401bf044bf0000df809e600000c004048c60069080210085b200015f0100bd1803d8200be820f300005f40408b860003080594081e600037501014a1800f02032a00023a0202943001f8405b200046814016b600960808dc00089a280e70406540008e8081fb080174080a200007b0100cc180600200c30201e60005f40403b04017f0402880009d8080ae0c027c100564100510002b80202520005401003c2000f4200438002b60200784001e84007980056c140564a006610019c90012c1002880009602010e000ea01006c0001fb880ac94026960006c0013e09027a08003600124010bc728170a4000630070b1a002d002810d001440140868007e006ec340036000b42201e840002d007141a000d802060d0004800528880f0100002401af8680010804403457f0a039c100a02180003c2058090054200003601310d0056200002a005a090000f008686800048024434001880000180548340000b02201a009c400000a02681a27305020e8805178c00002502c04802b1000001c02d0480000a0434340000301221a0000081550d03e598846022611824b8580⟩
def w5 : NamedWitness := ⟨.typeQ,3,[8,8,13],[3,3,3,3],174156,[1320,816,252,624,0,0,0,156,0,0,0,0,0,0,0,0,0,0],unpack 17 397 0 0xb4900002e85b4750002e85b34c0002e81b3310002e81a41c0001681a4010001681a15e0002a05a1430002a099ed60002a059ebb0002a059630000168196150001681922e0002a0192130002a018fa60002a09007e123e2c0002a068d58000f60655a8000f606c9d60004e26c9d30029426c9d24002426c9d180072265a748004e24215b8013e25e66a80021440dbd408f6a00624d00f2a006251b3b82001389b3b8100a509b3b80c00909b3b80801c89a5cc1801389085524010e97998e400851036f5023d3901893403c39018944036c4ad640001b01a0bc0002ac900362278d0001cb164630000061400d888f0400072c176f80002ac175b400001896cd800027096b94000270563fc0002b8961740006cc15eec000048156100000e49002a200474454cc000498101321149100013b054400001d1240a20800f3113ef0000ea0539e0000ba04077a800ba1134d0000b584e8e0000ab24e3d00000624c0600009c24bb500009c249cf00009c2492d0001b324001e800a5106030001098403f6800ba105610000b58451000011a244bf0003ae2446e0000ba2441d00034e26619c00030040330889880001f8589370000c096af200012c16ad700033014c920003e414c0b00005412e320004e052e1700033090fd200044490f660000cc10f4b00005450948000468902a30003a8101b0000858997eb400559197e6c00439197e4800769197e2400d99188bb400559188b6c00439188b4800769188b2400d9917998c0024d101c8400528c6a68c003005020a41a96d000cc05a9490021c4406190030030009044c08c0004814c068006d914c044006d910234412fed000c6052fd200030452fc90051c44082902d9b40033012d9240087110f468006d910f444006d9101b1c03ced001cb043cd200030443cc90051c4432bb000fe542dab000fe0403e540a38c001ec501b030111c408f4c00a2c108de4004c81065ac0043850656400360103ce4008b8d01464008b8d014a5003c3001b04403690007e44032a0001e0402910009c44022e00030440213000e444017a0000ac400e10001e4400750001e4404bd088b1e00168988b12001f9100c94222c3c00122622c30009c2622c2400c02622c18040e2401d5088b0300d0897980f0007910372401038c6a51e007b096a51b0057116a50f0067916a506002f516a5030085915b21e0095515b20f002ad1025e401de8c4bf1e00c1894bf1b00ad514bf0f008ad14bf090008514bf0300dbd13cc0f0007912d91e0057112d91b0057112d90f0067912d906002f512d9030085911e60f002ad10f31e00dbd10f31b00ad510f30f008ad10f3090008510f30300dbd10dec9003f890b64300058d007e5028824007e240265402163023778023d242370c00c2340189407989001f8906543002009024f500f378048f240cc1400d9e00859100a3e00d51100fc5001b780330440145800365400df80330441c8140bac40006a80720340040800ba44003fc002844001c8003e4404bd097e0240168997e0180115197e0140349197e0100270997e00c0300997e0080a5090079c25f801033025e6005001e45a940a015c440c490040e31a940902ac25a9405019e45a94010211c56c809021c456c80500ab452fc0a02b54409550077a312fc090318252fc05022b452fc030021452fc01036ac4f3005001e44b640a015c44b6409015c44b6405019e44b64010211c47980500ab443cc0a02b5443cc09036ac43cc05022b443cc030021443cc01036ac437b0300e82401f940a200c01f8900f9500858c08dc240774908dc0402b0d004c501e603007e2419501006a340679403cc2415009033050036090216440859400a224096710042500cc10006c2402e89005108005490036240cc11072050372100018e41c80d000fc802e91000fc400a110006c800f9100bd4001c8c97e0000d68900184006f0c88b0000d68900723002e8802d011a940002d0040439002b82007e045b20000618102134007b0c05402009f044bf00009f010060400960c2d90000ed0900fc400078c04c22079800017a140571002fd301ed880174103cc00016b040cb080ca8000340103c6202d90000361423700030024195000300241440004e6240f78802b4100f300029e040a988028800090010300300be8801a6100510001900402410010e0000a8100904003cc0002a1403e540168400c7880048100288000690400314006c0004b1100de500d3900036000a089010e4000304001b00003010a68504519005f43132f040018c14c40101dc40005a0055834077100014401560d000fc003f0d000d800171102b8401e78c007810002d0007804001b002eb340012001a6440c49009063001e0400024001e01075650174100001e03108d0014400006c04bc340109000015008b890000f01074d001c4004c8c00009006d890000301368d0014400000a04bc341d59405d040000090c42340109000001c08b890000141074d0032400444c00000c06d890000041368d07c833fcc082eec10bbb00⟩
def w6 : NamedWitness := ⟨.typeQ,3,[8,8,14],[3,3,3,3],2990628,[14784,10680,3396,8064,0,0,0,1344,0,0,2688,2688,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 21 462 0 0x272b20002583e68920002583e4ad88005403e40b88005403ddb770005403ce8770005403e87946005403e7d746005403de0844005403ced844005403cb4900000244e8d73001a405e8d580024c05e8d4f001a405e8d460033425e8d3d0031bc5c03a096a34d00093013a34ac00c6f13028c25a8d22002a004c0c3196a3464005df139570c0069013956a000930179567c00690139565800d6697023825a558d0005404c052e16956100093013002c45a557b0031bc4c0e0e96955c8006a213030c65a556900177c4ec9d60007e04ec9d48002a05ec9d30005404eb08480067e5ea66480067e5e5a760007e04e5a748005405e5a730002a04e276a0006a23ecee08007e05ecee06002a05ecee04005405eb08060067e5ea66060067e5e97308007e04e97306005405e97304002a05e64248006a23e9c448011c15e9c41801fdd5e9c406011fa5e9c402025835c01a884b1d200009f01b1b700024785b08e00024781b07300024785006a212bd2800027c06bcbc00091e1401a888ae0600009f01adeb00024781a6a400024785a68900024785a66e0001ef05a6530001ef01a41c0003a081a4010003a081a2a200014705a28700014701a15e00038e85a14300038e85a01a000147059fff000147019ed600038e859ebb00038e85977400024781975900024781973e0001ef0197230001ef0196300003a08196150003a081937200014701935700014701922e00038e81921300038e8190ea0001470190cf000147018fa600038e818f8b00038e8169e40002478569c9000247815ab4000247855a9900024781006a220b49000025804b42400091e0477d000091e04776400091e168d46000bbe368d3d0002c4368d34000bbe368d2b0002c4368d2200067e368d1900067e3673f60007bc366ee600051c366ec2001f803669d60007bc3664c600051c3664a2001f8036559600096636558d000bbe36558400058836557200067e36556900067e3637360007bc36322600051c363202001008362d160007bc36280600051c3627e20010083562960002a0356272001f8035626900194a355d86000048355d62001008355d5900194a346f960002a0346f72001f80346f6900194a346a86000048346a62001008346a5900194a36a01200013e2623290003f03623278006a236232600015035e66a8002a0342df90003f0342df7800150342df60002a03428ea8002a03414a780033f340a8780033f340417d400f2a00417d197f8e000fc0d97f8d8019a4d97f8d000540d7998e400a80d0cc0e000fc0d0cc0d800540d0cc0d000a80d0a38e400a80d0528d800cfcd02a0d800cfcd0105f5003c390105f4682f00002c4167de000091e1678d00002c40646300002c406412000091e063c100002c405dbe00002c405d6d00002c4058ff0000942155330000402154910000402053ef00016861539e00003de0534d000168634e8e00002c414e3d00002c4046030000402045610000402144bf00016861446e00003de0441d00016861400a804a7e800005881a7cd00010081a797000201050065a2262e00006a20400f788989d00005881988200038e8198670003a085984c0000960598160003234597fb000536490065a2226200006a21400f788896d00005885895200038e8189370003a081891c0000960588e60003234588cb000536416af20002a9016ad70002508100a382132480005d005309800273c25302c000e3704b8c80006a224b85c0009420400a7480fd2000540010f66000774090f4b00038dc90e58000451810e3d000451810d1400041409094800016209092d00001b09091200008d0506c000001b0906a500001b050116a325fb6000ce714045a8c97eb4000960597e6c000a80d97e48003480d97e240039c0d0116a3222f6000ce704045a8c88bb4000960188b6c000a80d88b48003480d88b240039c0d6a6680029b8d6a6440029b8d6a5480004f8d6a524000fc0d00dbf416ce3000a5c35301a001218353011001218352fed001260352fdb0007ce352fc90025da34b69a000a6e34b691000a6e34b6490003f0343d1a001218343d11001218343ced001260343cdb0007ce343cc90025da34036fd40a38c0029b8d08f4c001a2ed0528c0041eed03ce40004b0d028ec000468d00dbf50058f8400f0c0058f8100ca8002b14500bac009a605008280039f05008040039f05007740006205005e80090c45005580065b15003180009485002f40009495a71120020109a710f000f6cda7103000dd4d88b1e00702cd88b12002f88d88b0f0055e0d88b060081a8d88b03007e00d0102c41e60780181b340de3106a51e0134e8d6a50f000c18d00975416c87802c25352fc7807c53352fc6c00396352fc3c00243352fc0c0070b34b643c00306343cc780070b343cc6c00396343cc3c00243343cc0c0070b340dfc940a21e007878d01734500f0f0c08dde00348090511e00c660d03cde015ee8d012a2001a88900d9e007411500a3e002f889006de005f1090540050188e90001aa0428e8da7101801e489a7101403510da7100400dd4d97e0240702cd97e01802f88d97e01407b84d97e00c02accd97e00809840d97e00407e00d0102c41e60090181b3408389004d3a31a940900d2025a940500c6f34024f105b20240b094d4bf02800e58d4bf024216f0d4bf01402eb0d4bf00401c2cd2d9014031bcd0f302800e58d0f302401c2cd0f301402eb0d0f300401c2cd037f2502880901e1e3407759403c3c302370900d20241440902bcb340f309057ba3404a46006a2240360901d04540288900be22401b09017c4241500140623a400063910a3a3401ef0c97e000100f81007bc3222c000403e1401500802cc411a94000233a04039790006a2300b4fc801347116c8000130e0403a98c012cc201155044bf000160981005643006a2042d90000bfb810051c4003e64c00d442006ffc41e600008694101fa13011ca040f300011ca01011463032a000163e04003d8c0b64000db7850051c30042f08002581023700008fa04195000264604004f94033d2201440000b9a14042f0803198100f3000319804031c8801a1c100a20001a1c0404518c01662100510003afe0404380024e40403cc0024e414025994010da400e3a48006a21002880006a204021c000bbe04056814006c00016ec901a67500a03900036000fbf89001b000b31010495c501565500984f314197840018c14197810139840005a004a703404e610001440129c0d000d840052e8c000fc016d281000d80026ad10133240002d00661a340096100324c30001b00612004009f1401c2640001200128a3402119005f4c3010440400024012af810ec64503ada100001e01dd78d0001b004d00d0000f002b78d00003003f00d00002804d00d0ec64503ada100000241dd78d00001402b78d00000403f00d054af335048484e13211384c80⟩
def w7 : NamedWitness := ⟨.typeQ,3,[8,8,15],[3,3,3,3],261560,[2778,1834,472,434,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 17 360 0 0x1ccb7802a92423da800ec55ccb0902a92423d3900ec54082c49e3400009818f040008c4163fc0001509007f20036446174000364154cc0008789002e214910001f00401b0851000006c850191213ef00033e0405448033e1134d0000cb0492d000231246030002a92456100021e245100002a9244bf00055a2441d00055a269e5c000132662e0001d826619c000c6062620001d82624dc000c614031886ad7000364500c6213248000d91531dc000b31530980027815302c000b314b8c8000c624b85c0019f043f48001b2243edc000b3143d980028b043d2c000b30438f4002a9241fa4002a9140b64002a9140a8c002b10406c0001cd242790497eb400310197e48004e0d0ada425f89000ff1403b10029e1222ed0071e0622d200138342b69088b24003fc1798b400e70100ec41a9a3001c5040c5046a5b401a5416a52401ce810695116cad0041e05301a0088045301100880341c5d005b1112fed003f8052fdb0022c152fc9019e934f32d0039c0416a442d9b40100012d92401ce8d1e6b402acc103cbb00f2840f468003aa10f444022011014d4000e4c0989103ced005b1043cdb0022c343cc9019e93403b0c00ec10289b000ec0423790051b140f39004f5540a3b00172540519002313405054005e8003b1100288004e95001f800aa9501944222c78079f2622c3c02753622c3000e43622c24049f2622c1805782401d4c88b03022f897980f0062490565402b68c6a51e0188096a51b024cc96a50f0182896a5060002c96a503024cc90479416c878029e256c83c0432240ddd00e64312fc7808be252fc6c0f71252fc3c08b3252fc2403b3252fc0c0f7124f303c018924b6478093324b646c093324b643c060a24b6418000b24b640c0933247983c0432240cf900f31e030cc90f31b03dc490f30f022ccd0f30900ecc9033e403cc0c0c333437b2400d12428878042a540e294056d3023778038a242370c01e33414478026d54153cc03cde01f949012a2001d0904815003678039544028f806b22412054006de00e5490052200301500516004e0901d85000df80466242f194102c40006a8104734004680266b40045c0266d4003fc0266d4003480189c40033c0189b4002dc0189b4002280440540010800ab54000fc00ab340009c00ab3401d5097e02422f89009b325f80501da265f80400e4365f803049f265f80205782409cd097e00422f89798014062496a502824cc903bb402b68c6a5024116c96a5014182896a5008002c902ebb1a94010845a40e8105b20240a7895b201410c8d4bf0283dc490377403990c4bf02422f894bf01422cc94bf00c0eccd4bf00445bc93cc01406249090a30b640a002924b6409093324b6405060a24b6402000b24b64010b3124099501e6014073490f30283dc490f302445bc90f301422cc90f300c0ecc90f300445bc90dec0c034490a20241751505345015b4c08dc240e28908dc04078c9051024105c904f0500f30909ee341205400d8240e55101d8500e55000a2240344901d85001b09063e4401446004c240144201382407614003624119890bc65040b100018e4411cd000fe8099b5000fe4099ad000fc4099b5000b680626d000b640626d000b440626d00026802acd00026402acd00024402acd01e340164cc97e0001438901e340164cc88b00014389090a21a9400036f1408dd00bff216c80000d9141051006593044508016b112fc00016b041600c2d90001be4901e3400760c1e60002d509049f401d60c1062203cc0001fe040aa4c03202032a000085042d900064e24288000093542370007c5240b7c8065400065c105100029d8902a930274c80296100f30002960404884028800181410659301348801971005100019704078d0010e00069c901e34003cc001a72403b1402a9401ff0800a20001d0500870003191006c000564900ec5018f9000360021e0902a94004f48003e90006c0003e8453214102c4000630056d34111f00016804550d049f400051010fcb40be90000fc007c8d074840002d0138d340b110060a30001b008801413fd00004800ba8d0ad5400009018223426f540df2404414c0001e1e94c900ec4023bcc0001b004949002640000540620240003c090bb40c40c0000900c40901bd400000c08b0b403b1008ef300000a01252426f540f9c404414c000025e94c90026400000706202400005090bb40c40c00000c0c40901bd400000108b0b40d3d00b3f326ef48b6e012e8d00⟩
def w8 : NamedWitness := ⟨.typeQ,3,[8,9,9],[3,3,3,3],12504378,[100560,45684,27438,26586,0,0,0,49458,0,0,13506,0,0,0,0,0,0,0],unpack 23 157 0 0x2cd3000062dc1b33100018b706907000062dc1a40100018b7068d58002b8481a353c007cff868d34004c8541a34ac00fefd0655a800229bc19567c005757065596004c85419563400fefd06321d0017f10189ff400381606c9d6002b8489b2755007cff86c9d3004c8541b274900fefd065a7600229bc1969d5005757065a74804c8541969cf00fefd0631f48005ac618c7cf0038160627d3c00e0581b3b8180124b16cee0400492c5b3b80802496169730600492c5a5cc100124b16973020092585000d4c46b940006232055330000229e54fbc00008a784cf900008cc41180c0001db80623230003073188c680018390622ff0000817188bd8002d6304027ae4222ed002991c588b6c0056bb04027ae4222d2000c2dc188b240171c00409e0a41a9a300ad60454c08c01bbac442dab0008b0750b6640012855407f985023d3004dde4503e4c007f985622c840060e4188b1e000c1cc622c54000817188b120016b1c622c3c04a7d8988b090056bb04027ae4222c1800c2dc188b030111632411da241a947806d94414bf1e01d5d5c42d924008b0750b643001285540613520237780755d010195bb403cde00345305a940b011a7916a50280469e440ebdb401b45021a9409007c7856a501402e42c5a9402011a7916a500409526c407cabc12fc090b149854bf01401882c52fc01027b4d12d902c0469e44b640a011a79100657102d90240f79524b640500b90b12d90080469e44b640102549b10f302409ed3443cc0500620b10f300409ed34405bf8d003ed92023709047334508dc0403cc554195090082b15065404020ac5409ef7500f30903cc14503cc040053b5622c00004f2116a500002806c56c8000022db1030a63000dbc084bf00006b4314b640000180710305fb00f30000605d242d90000d8c7508dc0009376d41440002cadf5035e4b400af8c800af8c403cc0008c70040a200004aad50144000a9a154028800152d7100360008ec2446e5475041fcd4037cce10006300a3bc010014400ab8044002d000baf1100024008b06446e5475041fcd40000780a3bc010001b00ab80440003c00baf110211b140000300069a44280d7501dcb5400000906e8f8d0087e90006984c00001c01a611402c70400000504878c90029d90018708800000c09ff014042a8400000105967c9011029405006500c6d5cca84ab889a57804322ba80⟩
def w9 : NamedWitness := ⟨.typeQ,3,[8,9,10],[3,3,3,3],43341,[192,96,48,96,0,0,0,0,0,0,24,0,0,0,0,0,0,0],unpack 15 435 0 0xb1d20001826c6dc000601b08e0001806c1cc000601af4a0001826bcbc000601ae060001806b7ac000601a6a400018069a24000605a41c00024169004000901977400024065d6400090196300000c06585400030193720000c064d5c000301922e0002406484c00090190ea0000c06433c0003018fa600024063e2c0009018d540000c0634e40003018acc0000c062ac4000301a35cc0024168d58000605a34d0006c168d2b000905a3488000c1655a800060595658006c16558d000905955c8000c1662d7000181b2758000c065a760012017aaae000324f7ab8000c9799aa005a0404840052b1a9aa801aa10a3aa00545423da800f15052aa00185403ca8014b500bca0022d4021a8005b5b3b8180241697304009053d7d24006265fe34009056a68e408435302390030500f0e40845402eb9009150084e40365400641e608100a8902a106a52040ba24288810259508de0409c541448101215001ac417bd682f00006019e3400018264b4000030100c08918c0000c0641200003058f040003c15e0f000108176f8000300402421d6d00006056f600003c0403611b8700004816cd80003005ae50000c0563fc000300585d0000c0100d885eec00012057190000c0154cc0004805491000120100f085100000181403c20054113ef0000c014e78000481534d0002a013b7c000481403020e8e00006010120438f40000c04ca80001209315c0004804c0600012052ed400048049cf0000c0124b4000300488b0000c051fa40003004603000120115840004814510000120500a8812fc0007e1446e000120501988107400042169fa0000601a7cd00018169e5c00054598b8000122662740004818988000242625b400090589370002d16232c0003016af20004525ab5c000b455b56000151532480016894c7700015053098001d494c0b0001804b85c000b410fd200018243edc0005450f6600018043d2c0006090e58000180438f40006010bd00003c042ed400091500308094800024040182024b40006050060806c000018141a94000c050402000300406c000061588bd800a8140243222ed001ec188b6c000c3622d200080188b2400a834036300b411a9a3000a81004906a644002a35a96d0003c56a524009004042416ce30019855b2b4003f1408a400e431302300024500c104c0440018152fed0027c54bf6c0060352fc900540d2da44003c14b66d0003c52d92400901479ad0013c50f4440048343ced0027c10f36c0060443cc900540d0b66400185428e30016950a26c0018540665023d300060d08f040006542379000195079ec00185419590001950528c005a54145b00031503e4c0066540f8100019503ce40006540a3b0003150146400065406c5003c300061100ec4001254030600025500bac003c5402130021150080400365401dd000915006e4002454019e00061500654003054017a00061500558002d54013b001a55002f40024569c44800c09a710f00602622c7802a0988b1500242622c3c0360188b0900780622c180250188b0301500408d3005721a947803001009106a50f009c25a940c02401003105b21e005434105300bd212fc7802b814bf1b00c0252fc3c030014bf03015034b643c0300d2d9030090043cc6c030010f30f00c0043cc0c054010b65e0006542d924007950b643002a5428878024150a2090018540905003030237780270108dc90024541e6240061506549002454144780271503f1403cde0018340f36c0061503cc30018540516c004950144300185403d380025500cd400d9e0030440366c006d500a3e000354028ec000d5006de00335401b6c006d50037b0003544025015040006a80534d0014d001c54003840041500f08a7101803c169c4050120900f0c01508a7100803c169c4010090997e01c0181409c3003621a9409049856a501403c25a94010030500f10006085b202403c1407e40174312fc09010854bf014030352fc01009052d902400c14b640500f0d2d900400c143cc09009050f3014030343cc01009050dec0400c5432a03001950a20240ba5428803007950379408dc2408434237010061507980c01e5419501006150510240de540f30904f950271400d82402444036010031500a2240905401b0902895003624078541b0500063908a0d00120c0045400363001150901409f1000020466aa622c0003c057980000182400c2005411a9400036010300800c045b20000780402d3006f200f0112fc0003f013cc0000182406010b6400036010080801f041e60000cc040303006020120103cc000360100494012040dec0006c0432a0000c010060c00c080b640009c140602000c102370000f010654000a80400c5001820060101440001e01006140180801e0403cc000a804048100a200030010060c00f0801e040144000e40402a50030400438000301003140150800f3000301404550018400181002880009010087000480401b00006d501814012100108800360000c0400c20006c002d0105a14039100840c0018c0a2c0400c4009c300051003c0500c0c00304000fc009c04002d00360d0240c030040006c00780400120004150390c021040002400b404000840030d0a8140ae100258c0001e13202400c400ae300006c021090000f00a834000240090d02a0c01208000030078040000b0048d07b140ae100930c000025372940000500d8d00000c00c34000010150d0258c4b308879048a2a0⟩
def w10 : NamedWitness := ⟨.typeQ,3,[8,9,11],[3,3,3,3],2225826,[11544,6888,2328,7956,0,0,0,7080,0,0,0,0,0,0,0,0,0,0,0],unpack 21 214 0 0xa41c0002bf81a4010002bf81977400008581975900008581963000008581961500008581922e0000e70192130000e7018fa60000e7018f8b0000e701a35600063481a34d0001fc81956a0003fa8195658001fc81b274c0001809969d8003fa81969d2001fc810341441a9aa80381605e0f05001b015dbe05001b014edf05001b014e8e05001b0165fbf400366140a5fd06a68e403c5456a52040580118f040002316970a400012ba554cc00031ce94fbc0004eae533e4000433e92ed40000264115840002d36588bb400326a5015c611a9a30049b605a96d00053894074b904c08c00c3ea54bfb400068a10045f112fc90014e804b66d000750943ced0001a2c43cc90019471428e3001fa454074b94008e81023d3000306040f930005ddd403c3000b465622c48002760622c3c008224622c0c0066c45a947809efd25a943c009780407d4704bf1e01e95a92d90f0025e090a21e005fdd5024005008628808dde003378108dc30001b7503cde00a2bb500d9e00123150c6ed50006a80288c440aee086a502803220500edc400b6b886a50240b46056a501805658501c0821a94050168c1401e6086a500c004685022b021a9402015901402bf9002dae21a940100d98152fc0a02a9c24176d084bf0240c51054bf0140edf094bf00c07c3854bf0080aa7050572a212fc0100576140d20082d902800f0052d90241191052d90180565852d90140ca5092d900c022c852d90080e10092d90041191090005a403cc0a02a4224168a880f3024009d850f30140edf090f300c07c3850f30080aa70505a2a203cc01002761400319408dc2803228900dda50067e0808dc24040805000c6502370600372242370500c0014237020070b5402749408dc04005d05000c6501950a006961400139406542403a20506541400c1950654080104550045650195010067814024d9402a72200f30900c30140f305001b014014b9403cc04001b050045650051090021c1405105000d854011594014404008705033a8500063901f7444035114000fe8000c05000fd8023215000fc80355150006e80030150006c80030150674450000810458a4400026001845622c0000522240078d06a50000408c55b200006060901a77c00aa22800e34112fc0000efa04b640001206147980001818240351d0045f3203cc0000ef4142d9000062a542370000acb54195000033c1414400010325405bb14004b92002b8c403cc0003648102880001c15500b8850009cc801440007ca4500a200069c15006c0001eb5500360008875510be4501c3b10043d4300063013e1e040051001d0144002d000ad144001b000218540ce350000240003d850eb805030bd1000918300007838115240006c016d7440003c00933440000c017b24408d794030b4400bbf8c0000247e3d85005f4400000701fda240a230c0206a200000500fb41402460c022aa200000300da41401d70c02d4e2000001031a41404969007b24319a9b888357710a34a00⟩
def w11 : NamedWitness := ⟨.typeQ,3,[8,9,12],[3,3,3,3],428088,[2292,1332,480,648,0,0,0,12,0,0,180,0,0,0,0,0,0,0],unpack 18 435 0 0x5352000054069a240002a0b4cdc0001505a6530000a82d20e0000ae06900400057032ee8000150197590000a80c91700000c06484c00006031f4c00003018f8b0000180b4f200005415a7240002a0ab56800015015a990000a80969200005404b4240002a023be800015011dd90000a80d1ab0000ba168d34002d00b4695800cf05a3488005ee2d1a32000ba1655c30019e0b2ad40002e859565800a202cab1a0033c165572001470b2ab48002e8589ff4001b62d93ac000cc065a760005a02f3354005a116a6aa0009c880a69400e2981475401878102522805c73023da803a80201e54008f5100bca001aa8d9dc10000616cee06017a0b4b984000185a5cc1005e82d2e6060156169730200ab0a1981c00018d0cc0d805e82814b8c08f4e40d622829472004b140f939019c8a01e1c814b9100bae404e08804272019b45e6081023422d4a4080a2115b220404f2880a2d40a2204094e4846f020aa154006b105a7a3626000012090012095fd800081010187895ac80000901006c113c6800081c1008d10003612463000048031e08000e34176f8000264080468875b400018c2b5ca00000c258ff0000c00ac2e8000cb415eec0000902ab0800005d2402ac42a6600022b054910001c082a200000dd45011e889f7800121814e780000900a69a0004ce04007a21d1c0000f504e3d0000f00a5da8000030524b400065a2803484180c0001c808ac2000381145100000d5120162104bf0001cb0223700001205107400099c2cc4e80000c2400784002584898800018c0c4a900000c0624dc0006612d5ae0003d814c920003482a6130001b024b8c80001b0a5c2e0003d850fd20001684872c0000de2438f40007c8217a000039090bb50001fe483f480001b240bd0000379205b2000228102a30000de080d80001aa2623230005722005a32231a002490b1176800de0500482111720000c0588b6c007ec6801a5088b48008346c45920079215e6630013fa2036c41a9a3002011ad4c880098516a5b40039c8b529200261456ce3001fca2b6568003551029a2098118007e05012f20980880112854bfb4005468a5fb600048452fc900241a25b5180030112da44004c288072102d9b40001828097902d9240000c28f35a000d5443d23000caa2025e403d11002251a1e76800a8d10f36c0009088097900f32400894286576001270428e3000a22a012950080a600858408f4c0066c08478200041342379001121a004e5014a30005e8a0a2d800004501232807c9801da4d03d74000e4081e7200482140a3b000bc8a029e800a58d0146400904081009400f0c0080a880762000cc4403690002d2201a70005a71007fa80175801015100a44000c68804da000c944022500031a201098014351006780019588027600313c400e100004a2003a8000251002d214e236000901a710f001f28d3884801a4469c418011d234e20600b29188b1e0026a8807b1088b0f0033c0c4584803664622c1801fe23116060139917981e001bc881c510023d18d4a3c005e816a50f005c48b5281800cc456c8780220a20b46412fc7802251a97e3600d3914bf0f006788a5f81805ac440126816c878049e04b640c0066221e63600d3910f30f00678887981805ac4437b2400b21216c86008e010a21e00b04a85104801a024047a602520808dde001da0846ed8001c242370c001e0200f0501e6240058120a23c006495010928052b300f378026e92047a5003678011ea201b3600259100a3e001e08811e94006de0029a88036d80096441e78a0aa1d0087318003540d824100027001088d388120048469c406001fa2012f429c40500720b4e201800605a710080b10280121003de194e200811585798024050a8bcc00a00994410c28352812085835a9405011d22d4a008167515b20240cd88ad900a00e7440e7c803b28c4bf02400902a5f80a0288452fc010385a2798028026512d90240198896c80a023a44b640102cea23cc028039d10f30240e16887980a0288443cc010385a21bd80809c050ca80c006c48180140a2024020a48033140a200c0294480f90c03601011b8481f20508dc04027c280529407980c01984832a02013e141440903962a044d500f90601e6120546140b1ca006c1203e4440720a00511203e44401a4a00361205e84400d89026d220e0740006390d9e1a00318800411000b64011888005a2008c4400099004622000488023110e9d2800040854c1101262001f83005f425388000060040354800b70c88b00008dc280408c01201002dc11a940002ca0201aa40029440106845b200009e4080d5d001ce18021c200dd4225f800072c040054800b70c02d9085b20000b4010015200774107980002f102018c4008a0601a8840f300018e408654000078042d90003c00a00813023700026282001b30025e2032a0003fc0408ca4006d84051000049208006cc01e990054e100f30002eb020222200a5c201440001140404bc6000308031e0802880019b0101290000600808700021f4403cc001262201a45003608006cc800780801440005281008700016e8800cd4006c0000a28809914025fa000c32000d80002d020036000af91038d280dce402cb864168840018c0c0ba08056d00522180028800c3c501e49808f410003f0002702001b0002211008d200daa30002d004dd0a065d300c9c2000360009c040012000bc22033e401b546000120061e140008403841a1f3e50311480000f008f43402fc80000d8089434002c80000780786340002400511a019e400ed060000180282040000b026a1a14be5025aa805b68c0000250da02803a8800001c00b4280000a04a7340000300ee9a0000081788d03c199b28b213e0c2429840⟩
def w12 : NamedWitness := ⟨.typeQ,3,[8,9,13],[3,3,3,3],116354,[624,396,114,408,0,0,0,306,0,0,0,0,0,0,0,0,0,0,0],unpack 17 230 0 0xb34c00024c1b33100024c1a41c00024c1a40100024c19630000018196150000181922e0001501921300015018fa600015018f8b0001501a3560004b01956a00027c1b2758004b01969d2001809033c5023da8030305e0f0800392553309003214e8e0500331406a9408f4e405c4508de0402ad5ad6400001859e3400001898f040002641006c2001d2454cc0000c81008ea1491000004853ef0000a52534d0000932404144180c0000061158400024c912fc00024c9107400024c988bb40015d188b4800013188b2400217100d541a9a3001b915a96d0008745302300123452fed00064c52fc9000acc4b66d00087443ced00064c43cc9000acc42dab000071401ed4006e1028e3000810423d3004a31423790008304196b0015d1403c300105440057088b0f003d4988b0600013188b03002c5101fe40047486a51e0074416a50f003011033c40092084bf1e0002814bf0f0027714bf030036112d90f0030110f30f0027710f3030036110dec90000890a21e004695036920237780105042370c001104195240038240f37802f6240367800394410694001aa02cf91003941a940b00421401b106a502805e89015bc1a940901d12400e506a5018010856a5014038b100d841a940200a224031906a500406785009f412fc0a00692401ff0020a212fc0902721403fd04bf014015054bf00c054c5009f412fc02006914031904bf0040bc452d902c02d05009f40b640a011414031902d902406785003940b6406004214b640500e2c4031902d90080318900c640b6401019e14027d00f302801a4500c6403cc0902f11403fd00f3014015050f300c054c5009f403cc02006914031900f30040bc4508dc2c004c50069d02370a001ba401594022720237090138142370600132423705007f1423703007354237020085142370100f4141950900511419501005114011b4012aa00f3090270140f3050015140f301008a140dd540018e419151000fe803591000fe4010d1000fd800e51000fc803591000fc4010d1000b6401f91000b4401f910006e8028110006e400cd10006d8000d10006c8028110006c400cd100026401f9100024401f910579500008103c9440003e000f4400026001cd40000e00014622c000079c401ff0000621a94000099056c8000112c406490012c20067844bf00000e4100b420b640000ea14798000112c4061900162203cc0001b9142d90000ea14237000078241950000781414400011d240019401b720041c403cc000258102880004745015f200510001fb140288001264400d8001954417ad40ba5400c54c37c21000630202b0400510015c44002d002a644000900329442e8d408ac40000780072340006c010b440003c0099440000c011c440315402c4400a44c0000246540500a0400000700302408dcc00001409905008a4001c8c00000c02ac50003400a44c0000040ab05051c324bb88364b1081c40⟩
def w13 : NamedWitness := ⟨.typeQ,3,[8,9,14],[3,3,3,3],3621986,[17906,11164,4668,9362,0,0,0,2620,0,0,3654,0,2594,0,0,0,0,0,0,0,0,0,0,0,0],unpack 22 445 0 0x148698000c593a42bc00062c9d20ce0003164e904300018b2747918002d1d3a3c2000062c9d1dfe000b474e8eb70005a3a7474e0000c593a3a4c00168e9d1c960008314e8e30000413a7471380020c53a377c0010629d1b880008274e8dbb000418a73b48000144579d890000a22bcd8e00005115e6c04000288aed08c00014453682b0000a22995c300005114cadac000288a7256c4001c8cf902e2000e467bb6ee0007233ce8770003919f1916c00103578a03600081abd0f28c005113e7d746002889f3b24400144579d772000a22bce6a8c005113e6c28800288af35de400144579a4d1800a227bc1088005113da0d0800288a6d0324001445359c11000a2299db088005113cadd0800288a656b2400144531d011000a227cc4590005115e621a800288af30e040014457986ba000a22bcc3270000065d6e8a80028896b70f4001444b1ee2a000a2258f63d0005112c3486800288a61a31400144530d06a000a229867ed0005114c2d1b6000c99e117db00064cf05c8a000a22582d6d0005112c0d0280028896064b4001444ba356000444ab80128d6a34d00066249cab500022975e559600202c2f2ac6800289978dcd8001efcbc6e5a000a815e324a0006582f191300052f578c874001738bc5a2c000f7e5e2d0d0001282f141500032c178a01800297abc4ffa000b9c5ec4c480000d2f5d5240000697969d2002d3cbd40240000173e276940000b9ef555c002b9cf0b4ae0003927d9dc1000a2f5ecee060118b2f584030037117a9981801b88bd2e608023164da43040008a2658982000451398822000a22bcc3390005115e5fe3800517ae1981b002c8d388bfc001606bd388c0001b35e9c40a006122f4e2030086217a7100806414bda12000018c16d0240000c60a0070c12c74800010f83636e00024ac1b08e00012562d839800092b0400e18257a5000021f06bcbc0004958b5c0c00024ac1adeb00012562d352000092b069a24000495834cdc00038f05a6530001c782d2368000316069070000aaf8b4802000557c1977400012560cbac800092b065cf8000398032e460001cc019630000115e0cb0a80008af064dc80001090326ae00008481922e000167a0c9098000b3d0643a800010903219e000084818fa6000167a0c7c58000b3d05a7900004958ad39200024ac55ab400012560ad4c800092b04b490000495825a1200024ac11df4000125628eec800092b068d73000b368b46ac00001c85a353c002cda2d1a8c001767168d3d00059e8b469a00081545a34ac0097c02d1a44004cda168d190020580b376a0000a3c5992d000051e2cab8600166d16559f000b368b2acb0005ec85956340083742cab0800176716557b00059e8b2ab900133685955a40081602c6e6c0004241632020006580b18fc8000e3c58b4580008482c5a1a0008311627e20006580b13ec8000e3c577058000b662ac52c000fd5155d590001c78a748b00016cc51be58001faa28d4b200038f1663430005178b316b80028bc5989ac000e322cc3fe00071916c9d600045e032d3b00055b01969d5000a6a0cb4e7800667042d2b8002c612f3354005f801007bb2814754002cc01007b7e801e540047051b3b824009042d9dc0a00ebb16cee0200c6e8b677008012085a5cc24009042d2e61000a2f16973030075d8b4b9810063745a5cc04009042cbfc7200482340166c64bfc68017e0165fe330075d8b2ff19006374597f8c4009042bccc7200085156ce340008a1a3cf1a00045050cc0e400904686607000a2f3401986606606c00b3014330350075d8a1981900637450cc0c4009042851c72000851401d5c602946c00a391401d5c601506c00a391402d32a0078720169945e6081015d9121444080ea049918c00002f80c8240000612063c1000018b02edf00000bbc175b400002f80b1fe00006fc153ef0000a9c0a9a680004e7853a3800005de09c7a000017c044bf00009cf0220e80004e785a7e80000b4c0d3e680005a6169e5c00031783131000016c01896d0000b604c49b8000d5c06232c000ac8029924000125890fd200029a00803cc480e580001162080188480e3d0002382285e80000419042ed400020c92129000018509092d0000c28483600000614241a9400030a03117b000fb3010103f091176800829c188b6c00230e6c45a40019be3622c90019cb0ad4cd000028c101017a0d4c8800018416a5240021946803dd905b38c00208e2a604600003e4530110014d60a97f6800ba6054bf6c001d502a5f9200553004b69a000051825b488008240d2d924002194687a220029ac343ced00174c0a1e6d8003aa050f32400aa606865760004ff1401eeca051c60001131419a100018b02079c800140cd014640008da6803dd9400573a001e1800537a100774000fbe0802f4000977869c448009a7034e21e002e9c188b1e0060148c45890007f1040537a8445878018890622c180212503116060152c81027d6a003a4630004ec43528f00116905a943c0023f82b643c004c61103f9ba001da5312fc78020a2125b21e0011fc90decc000442086f64801162042887800355aa007805003dd86046ef001f342405e46a01e6f0010e60404a880048f1200ae75003678003aaa20f87d50177a08000d5013c9eb69c40600005134e2028060c05a71004021502cbf00a010dc140bbf08011224c6a5024026d04b5280a008b9156c80900ce01a019f8400e126600513884bf02407a36296c80a008b91428809004672a006eb50071bc6046e12013c9240f30902bb91a02d32500360900054a2014448024d49006c240494c481823140369e200031c8542f6d07fc4a80c52d400008109b0b93116000146385005a390014b611a940001d0e02011c14000aec600db6480070488b6400004f381000cd20012d23003eb44013fd444bf0000b46a0803570c00b30885b20000d970100562a003f3c1079800012f30203068300b27620798000544d0432a00002370216c80011380500afa9011b8000563010654000570228028f14014ae100a200005d40100d7a10034ca100f30001cc502014b8200a20001b180a014d830062a0200a200043200400834a00576d0010e0000652480798001f301401ab8a004739001e70d0014400024785002262800d80006d9a900ecb2802cba4000d80021af52003600094e01028fc2804a61400063004b8b5a006ee40090f46000a20091cb140237660007e008f4c1401a728022388c000b400a9d62800259001b2d180251510001b004c7702003c850024b88000240024ccb40fb986025da440002400ce820851ee540690ea00123c30e017440000f0546cb04011c280000d8032df340003c00ca19a0000600e2a8d06b062809826401353e60000124c3d02400005006ba5a00000805e40d0343b5829a50221f4462227cbc0⟩
def w14 : NamedWitness := ⟨.typeQ,3,[8,9,15],[3,3,3,3],67360,[430,262,84,304,0,0,0,252,0,0,0,0,0,0,0,0,0,0,0,0],unpack 16 200 0 0x29070000dc0d2008001b8196300000a832c2a000150648b8000680c9098000d018fa60001a031f1600034068d73000a82d1ab0003b05a34d0001a832ad4000930655960006a0802a225a7480054080ad41a9aa800540847a7200a956a520409d6211bc0806a263c10000200aa6600024c94fbc0001c823018000a30405cc91176800cc8401520d4d18001405a96d002982a5fda0051854bf24009d0a5b368014c143ced0028c287992004e8588b12000a831161e00302622c18000a0c458180059102b4802f821a947801e40b52878013c10166825f8f013fc92d90f0027820788808dde005702079bc012e241aba80cc90050a6000d50108c1001e801cea1a940a002b28085c00dc90d4a04818d15a940601704b5280a04d896a500c0180a05bc86a50080420a077486a500404a0a97e05017524013600aa484bf0240ec0a97e02818f252fc0302182a5f80405d454bf0041a692003d02d90280f2125b204827114b64060170496c80a04d852d900c0180a5b20101f324b640104e2487981405d450f30241a6921e602818f243cc030218287980405d450f30041a68a0091408dc2804e1202614020c4046e12035c508dc180360a11b8280ab14237030116480285023702013048028202370101ae28024501950a00182832a1201bc506541400d8a0ca810030141950100de28211200f30900d8281e602015050144240200a028808040140ec28098100018e41429a01e14000fe8068a2001fc81873402168001fb002a4402728001f900fb44003f10187a8005b400435000b6406822001690010d4002d101a0a800374013f10006e403a6a000d9004fc4001b100e9a80013202e3500024405c620f7d400020414fa20001f001d440002a0113a800050001b500009804f6a0000700104622c0000a64809341a9400008648013416c8000218480dd4014b9097e00007414b640001ac48f3000047c901da80291203cc0000d4285b2000220508dc00055d20ca8000341414400023348049500aad00184403cc00059820510000a21409290028800116140ada801440001e4400d800422a84ac501ae20035cc40b02000c60476c101838000a2004a8d013980005a00ee4d0006c004e62071100002402439a22c140ae680000f03c6010001b0074a20001e006b440000c01ec8815ad00bb200000481c8340482000003806f240c2180000281be1400a200150c00000c0c88a0720c0000040fc0a01df007ca6542021775080ea40⟩
def w15 : NamedWitness := ⟨.typeQ,3,[8,10,10],[3,3,3,3],36906,[210,132,48,114,0,0,0,0,0,0,18,0,0,0,0,0,0,0],unpack 15 481 0 0x2c748000849b1b70002126c238000849b0730002126bd28000849af2f0002126b818000849adeb00021268a88000845a28700021168578000845a143000211680680008459fff00021067b580008459ebb00021165dd00008419759000210658c0000841961500021064dc80004819357000121649900002419249000090648b8000cc19213000330643a800048190cf00012063f700002418fc100009263e98000cc18f8b000330635500002418d3900009062b300002418ab10000905d44800024974f70000925cf3800024173b30000925ca28000249726f0000905c518000249712b0000925935000024164b9000090589300002456231000092556900002415589000092555b8000489555300012054c70000241530100009154b9800048552cb0001204e14800024138370000924dc3800024136f30000904d72800024535af0000904d218000249346b0000904a05000024927f90000904963000024125710000914639000024918c9000092462b8000489189300012045970000249164100009245898000489160b00012268d5800024d9cfd800183669d600060d956a0001b365596000d8d956100012365572000b4d011045c10c002106c9d600024dac212001836a66480060d969d8001b365a74800d8d969cc0012365a71800b4d00fe85bf9e0021047c7b800d61799aa000935a9aa8017ad00f2a007b54021a800e55ac201800636a66060018d9cf0180063669a060018d97f8c8010b65fa46000cd97e49800335a9a39024cd5b38e403635302390018d00f0e4094d402eb900c750084e403dd69c47a0042da710d8003369c41e000cd6a520400db4036810253500a40403dd401b8100e5592d000009064630000c019048000090402a223c10000181000c8783c000451404521dbe00000c5009c875b40000905bd800010e16e1c0001e05b3600009c16b940001e058ff00009c1617400027257bb00007815c640001e35533000120952440004815440000192101c884fbc000360539e00012050030c4d340009c14edf00009c93a380002704e3d0000c0132a00002704c57000078930180002704bb5000078d273c000270492d00009c1222c0001e247e90000789180c00048045610001201144000048244bf0002a0111b8000481441d0002a01a7e800018169f34000601a7970002a0662e0000609989d0001826619c000a81005c88988000221625b400048989520001b0624dc000b41891c0001b06240400006588e60001086232c0007850070800dc46af20001f05ab5c0012c1000485bc200026156dc40003655b560004ca56cec000845002044c920008b04005200041131dc000a814c26000b885302c0015092e320001f94b85c0012c51f3800001a47b300004e91eb10000d8479ec0008490fd200042243edc000cc10f6600067843d2c0015050e58000211438f40007810d14000211433e400079500a880bd00001b042ed40009c100a84094800033040032024b4000cc106c00001e141a94000d8501b00001524039325fb600150597e480011b622f6000f8d0100c88bb400491622d20005ad88b240070b4076b1a9a30026456a644008135a96d000b4d6a548000f35a949001f2d5b38c0065356cad00138d0456c4c08c00091530110024cd4bfb40087352fdb00126d4bf2400f7b4b69100204d2d9b4002d34b6520003cd2d924007cb479ad00138d0f48c0034b43d110024cd0f3b40087343cdb00126d0f32400f7b4289b000555079ec0015540f93000135011b8001054044a0001f500f0c0082d403b100065500ca8000c5403060003f500df400bac00351402130023b50080400465401b90006d500654003b54017a000d750055800395403450013b002145004a400135400bd000e1500e4ca71120035269c4180036d00d4c88b120013040353222c3c01dc188b060022b622c0c01c2d01dac6a51e008425a946c0060d6a50f003935a9418006cd6a503007cb56c8780166d5b20f005a34115b12fc78002494bf1b002a352fc3c024cd4bf090049b52fc180030d4bf0300f7b4b646c0060d2d90f003934b6418006cd2d903007cb47983c0168d0f31e0034b43cc6c00a8d0f30f0093343cc240126d0f306000c343cc0c03ded0a2090015541e6240055503cde0004d404a880065501296002c5403678020b500d9b00065402f88001550061400bd600182403ed0028f800649006de008ed401b6c00cd5006c3001b54014ac00a1500522002ed40145801375018540037e0054040072c0043506f14001aa01ce369c40600c0da7101400db4030329c40201f89a71004001b65f80600c0d97e01400db4030325f80201f8597e004001b404cb1e60090030503d2c6a50240ff25a94050090d6a5004013b404cb0087216c809009c55b2014007b52fc090648d4bf01402bb52fc0100ded2d9024025b4b64050090d2d9004013b479805001ed0f3024037b43cc0500aed0f3004037b4288030085508dc2401fd41e6030085503cc24061d405bd0036090024500d804008d403ad00288900845006c2405bd401b010011500362403ad41cb500063909b4d06fd4000204264340273222c0003489798000018140392003c11a940003c0102bc802c045b200005a04039300cc200e4112fc00039013cc0000181400db00332003310b640003901004ec015c801bc41e60000cc04048300db200db103cc000300100854006cc012c40dec0001e040215001b3004b2032a000078100d8c017480b64000211403f302370000cc90654000b10401cd002a2002a1014400023410060c01d4801d4403cc000ba0400330075200a200027c100e4c01448014440144000c00406d2003cc0011c5018140038800a20001804021c0018c10181400fc80036000681402910006c002ec107694012d00018c02763402050005a0018cd0014400d334003f0016cd000b400a5340bd30001b0011410004800301411d3000090000c1000210083341c25004b402763000078306090001b00d33400054016cd0000f00a5340bd300002401141000060030240f4300000c01f8900002c017340000a005cd0a45403fd00708c36008000024d411400005010cd00000c01434000010160d020cc2ec885e0849ea00⟩
def w16 : NamedWitness := ⟨.typeQ,3,[8,10,11],[3,3,3,3],1939988,[8572,6636,1936,5104,0,0,0,2640,0,0,1936,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 21 289 0 0x277c20001603e6da20001603ecb854003c84ecb194003c85eb4508003c83eaa308003c83e37678005d85e2d478005d85ec9d3000cb84ec9d24006884c028496969d8000a993969d2008ae17969cf004f597969c600166978dc1200242978dc0f0035a178c7d2003b2178c7c600604178b39200242978b38f0035a1789f52003b21789f4f0040a1789f46006041766861000e9136684c000e91329c61000e91329c4c000e9131a9610019913002c05a97308002684e973060179e5e97305009de4e73c06008985e6eb060024e5e69a060024e5e5f806001275e5f804004b65e8a88000630168a1c00063016857800063006850c000630168068000630167ffc000630067b58000630167aec000630065dd00000ca065d640000ca0658c00006fa0658540006fa064dc8000108064d5c0001080648b800073806484c0007380643a800010806433c000108063e98000738063e2c000738068d580005f2168d3400034c068836000790167e160007901655a8001ca216559f001042065596001bf206558d000f920632260004ac0628060004ac06c9d780068826b08480043a26a66480043a265a75400058265a74800b96265a73c00e18265a718019ec265a70c01326263704800cf62631f48009f82631f3c010282631f0c00f78262ce4800cf62627d48009f82627d0c00f7825e0f4800be4259a1780043a259a1240043a256774800be4255d58400664255d578006fa255d53000664255d524006fa255d51800ee2255d50c00f7824edf4800be424a71780043a24a71240043a247474800be4246a578006fa246a53000664246a524006fa246a51800ee2246a50c00f7825a9aa8013713403ca80067b56cee04005282697302009de2673c06007762669a0600dc026649060024e265fe38007e8165fe36009de15a9a3903dae1403c3900a43569c47c0052825a9481007c42403681012a2553ef00000b00662e000033226627400033206619c0009480626200005281625b40001d22624dc000bb026232c000e5e05abc8000a0525324800101b0530980007fa144020000060243f480009360400868c97ed8006508588bd8006f38188bb400d9d0188b4800c110d88b2400d15850116e3005c5446a68c003c0c16a5b4003790d0138c30072f044c08c00624814c044000a58d00dfe312fed000cc2052fc90031a034b66d0014d2343d11000296343ced001ac0343cc90031a03428e30003825403c300116e54021300090f54020100085a5401b900034454017a0003825622c4801cb12622c3c01ce00622c24006882622c18013403622c0c01b6634042f8c029e021a947800c7a05a946c0157425a940c00986056c878016332408330c4bf1e00d22094bf1b0071e0d4bf0f00573094bf0900051814bf0300b120d2d91b0055d092d903002618d0f31b0071e090f30f005730d0f30900051890f30300b120d0b64f00150890b64300150890a21e00089d500d9e0064e7500be2000073500a3e002c0b5006de006e0b5006db0022715006cf0000695006c3000d11500522001cad50037e00352f508dbe50006a80231a365f80b004b6165f808002c0265f806016581402738897e01400138597e00804810997e00400460d020ad31a94090487325a9405005c8356c80900e752412d48c4bf0240a9d894bf01400e78d2d901401720d0f301400e78d08dc240290d500d824082b5500a22406c055006c2407b25500362405ce55098385000639036023412d2140002041b338d003563222c000207424004b086a5000082a010156a2004bdc45b200001dc4100f063009fa8800b00112fc000264c0403698c2d9000050b811e60000bf4890212c300aef880f300006d4810ca80002731500604502d90000b5824009e9400394302370000380141950000c08041440000c3454021f94002443005be0803cc00032b85028800030d15007ce5005be0801440004148100d80001fd550190b5004878800a20000f201006c0004025501f5a5000d8001970242ccd9402b7e40107c0c26e0c10006302bdc404005100346434002d001f983401bb940006c001c10d00ce2400009003c5634181b94013ac401f0c4c0001e07bba810001b00d3a0d0001500495cd0000f009eb0d020743000024019fc240f158c00003003388906ace50110d100000241efb8d00001402450d00000403370d0582432217f883e4ac1097be80⟩
def w17 : NamedWitness := ⟨.typeQ,3,[8,10,12],[3,3,3,3],73556,[420,264,96,228,0,0,0,0,0,0,36,0,0,0,0,0,0,0],unpack 16 594 0 0x2d240000604da3a8000c01b34c000210366620004206c748000240d8db8000489b0c4000090361520001206c238000a80d8398001501af4a00009035e5e0001206b8f0000242d7108000485ae060002a0201088adeb000090b465200042168a88000842d1438001085a1e5000210b42bc0004216850c000842d0508001085a01a000210b3ffe00042167d74000842801e227b58000480801e227aec000482cbba0001081975900021032e7c00024065c8c000480cb1800010819615000210327f200024064dc8000480c9ab8000901926400009032492000120648b8000cc0c90980019819171000121321d40002406433c000480c7ee00004818fc100009031f4c00066063e2c000cc0c6aa00004818d390000903159800012062ac4000240bacc800048175120000912e9ee0001225d154000240b9e7000048173b3000090ae6220001205ca28000240b937800048171cd0000902e28c0001205c4ac000242803011a790000240b4e4800108169ae0000902d32600012159350000244b25c8000489624c0000912c46200012156ad0000844ad4c800108955a4000090aab12000122555b8000482aaa98000905531c000090aa60200012154b98000482a965800090938d9000090270a40001224e0dc0002449bca8000481370e00009026de60001204d9440002409ae5000048135af00009026a1a0001204d2180002409a358000481006041692000048500604168480004852cee000090259a60001204a05000024493fc8000489258c00009124ae2000120477d00008448eec800108918e400009023192000120462b80004808c498000901165c00009022c82000120458980004808b058000901a356000091b39fb000303669d6000606cab50000d8d9565800361b2ac200024365572000b46d93ac000d8db275200121b64e98006c36c9d1800b46cb4ec00048d89da8000a831187c001b3622fd800786c45d700048d88b6600379ad4d54006935302a80060685bf20006cd0b7de00091a16fb00036342df48005a6847b5001a4d03e6a00181a030d401868007950036019cf0180061b34d03000c3428e3900366847a720108d0526980031a07c9c8027340a7a6000c680e44003c3903482805d7200911a711f80109b4e23d004835e608100366b529020108d4bf2040139a0439400da040691200358815636bfb00009c0d6b2000138592d00000903231800060264120000240c782000180576f800027020138875b4000090a0048c6f600001e0adc380003c05b3600009c0b5ca0000f0563fc0002712c2e80004e157bb0000780ae320000f0554cc0004802a488000900544000012048084313ef0001982a73c00024094d34000a80274700004e24e3d0000c0099500001385315c0001e0260300004e34bb50000786939e000138124b4000271244580003c347e900007828c06000240115840004812288000090244bf0002a0488dc000240d1074000a8134fd000030169e5c000e40cc5c0000c01989d000180330ce000a2040589113100000f140055112da0001994010d112a4000808401c91126e0006f062470001080c4808000d8988e60004b03119600048140391000a246af20000cc2d5ae000e4056d58000842800791332000009080a2213248001440a63b8002d094c5c0001802984c0019825302c001682971900024052e1700072021fa4000ae243edc00168087ce00003010f6600081021e96000b4043be80003c0875480007810e5800048121c7a000d2243450000180867c800138100a8405e800013810bb50003912173400012042dfc000302805420252000030284968001f8907e900021120d800003c241a94000fc28201000180902a3000030203600003004027192fdb0000c165fa4000306804e325f92001082c46340003cd88bfc0000da0169088bb400109b1172000063622db0007e6c45a40021cd88b24005a1a003d07998c00571ad4d18017435a991000666b52da00144d6a52400361a0408c5b38c00198ab6568002a3400da09811801a43530110013e6a5fda001ecd4bf24006c1a5b488003334b66d000a2696c92001b0d1e6b4001c9a1e9180066343d110013e6879da001ecd0f324006c1a16d58007234066281471800c33407fa811e9801863423c10009c6847040004ed08de40042da0f3d800033419a1000666832b2000e4d0528c00949a0a2d80036340f93003de681eba00138d03ce40069da051d8008eb4053d00135680a56001f2d014640069da0019400f0c006c0201d8800781403060017c0805d600178500a44000b0a0136800c004022e0007ca8044a000a850024a004260024050080400272200bd0000614015600188a80276002c010038400260200b54002f4002a82003a8004c069c44800c06d388780258da710300439b11624009634028991161e011a0622c18005a6c458180384d7981e0061a202d106a51e00ba1ad4a36008135a943c00de6b528300078d6a503007c9a027d05b21e006f1ab641e00b1352fc7805256a5f8d80294d4bf0f00919a97e120063352fc0c03de696c8d80204d2d90f00379a5b20c001e34b640c01f268f307802c4d0f31e00349a1e63600a5343cc3c02466879848018cd0f30300f79a1bd8c0012342d90c001868042502887800246851048009090042a046ef00150d08dc300091a0f312002454009180a23c0072240f378004868096500182001b3c0096040366c0024a806c300028900bd600070200c1000a3e00761201214006de00a21200db600c65401b0c00bca802958016010052200751200a2c00f85400820006fc019e040072c0070082be5015f200035406a2340033c000468005b801a0d0003f00011a000660002340009c01106d3880c0024da710140151b4e2018048369c40201086d3880202b8d00c064bf00c01e0597e01400d9a0180c97e00807e0b2fc00806634060a0f300480a7340bca0d4a04825e35a940500906b528020228d01c282d901205d4d5b20140079a97e048386b52fc0500ae6a5f8020348d2d90240259a5b202804834b6401011468f300a003cd0f30240691a1e6028057343cc0101a4686f606000cd0dec0804b1a1bd8080543432a01003c680c05028809017a680425028803006048072502370902f46846e0200d8d0084a03cc0600c0906540401b1a007940510240919a07984822e340212801b0480542402889008428042500181000d848012141e62013e0c0018e42bb0a002d3000434005a2001868005b200a0d0798a0001020f48d0060600d2129c40001d40809c30033111160000a215e60000060280db2003788d4a0001800400f1801e08032422d900004b01018060102200e10897e0001c804f300000602804e3003010001842d90000e4020138c0120400ae107980003300809c3006c1006d840f300012302034880ca8000780201c8c006c405b20002e8500606001b202370001ce280a2101950001800811a20042080a20000960402118042080174201e60005881008440048100a200035408078300091002e840144000f6020068401290001d02004900144400798002d0500e4a00544001d100278400a20001802010e000c604039280259001904001b000400500e82000d800550104daa04bc401531800318227414005a0001c680c040005100294680c830003f0026408006400036002042808a401051800f04000b4008d0203e0c0006c00990200794000480058a2048d003ec6004e10000900144080010802a0d088ea00fc4000078087c6817a300006c01084800430063100002a0150040003c02946810c30072100001200f00400018006088024400dc18000060144040000b0118680001400b8d0bcea04e64014d1873808000024a5f0a00002808634000030050680000202c0d02106342020a170933900⟩
def w18 : NamedWitness := ⟨.typeQ,3,[8,10,13],[3,3,3,3],4624,[32,16,8,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 531 0 0x16920000416d1d400082d9a6000101b33100020346520004168a8800082d143800105a1e500020b42bc000416850c00082d050800105a01a00020b3ffe0004167d7400082cf6b0001059ebb00020b2c60000406585400080c91700010192130002031f4c0004063e2c00080cab5000101b274c004120188a7cee002021c7ca00425a9aa800868145023da8014680a50052001e5400406cee040104ce781601099cf018021334d058042669a060084872c0e01090a38e4012a059408f4e4051a029000f0e4070a010ca711f002134e23d004240918d4a40810252fc8101048125003681004482850006b10406d7f6000101ad6400020b23180008263c1000100bb7c00030175b400040adec0000c25b87000204b66c0002056b94000412c7f800080585d00010280c217bb000080ae3200020954cc000602026452440001420108510000060202084fbc000e0a02044e7800020204084d3400060a02083a38000402020438f40004026540001024c57000204980c0004012ed40008024e7800081492d00010491160002011fa400040a3018000c145610001848a200003090102097e00050111b800060a20e8001c0662e000084cc4e80010998670004120108898800020b12da00042624dc00102b5790001416ad70006029924000d1531dc00100a6130006014c0b0004025c64000404b85c0018287e90002050fb70004121ecc000c143d2c00102871e8001090d1400021219f20008242f400018085da800205008404a40001010104049680010507e9000212010406c00002020d4a000c1410e000084820e800109040200040207ce0004240208036000040406540008480bd000101015f00020b2fdb0018165fad00202cbf12000410038445da003a588b6c004031169000804082111648011040120020c014235346003016a5b40100ad4a48020140420038c4c08c0050a98088018152fed00402a5fa4001450208025912fc90015096cda00805030816c92000451e6b4006a206100f4440039a1e768027143cdb000e087992010050caec0080219548008142dab0028285b32003050a38c0062a010c0a3680020201140a26c0021a0294014600e1023d3002c0847820010d008a047160020508e080020211bc80201402180f5d0004141e7b00100832d6003010656400c0a0a2d800c54040807c98010040f4b00202820500f39003028147600515014f40041a02958018041a28028c800434042801e1800a44042801d8800d140369000e8805b20015500a440038a0136800454022e000888044a000d10084c0010a0100800d1401b9000e8801c200291001d4003820110a710f00213116240062622c3c0304c4581802090208012300110d4a3c01005a946c0104b52878040d6a50600412d4a06018256c8780146ad907806090308026312fc7800c4a5f8d80209015801c312fc3c0034808212fc240300820400a1097e0600404b646c018496c878050d2d906006125b20601c247983c03048798d80211005807987809690f30900e1a1e6060382437b30008486f64801090b6430021a01140a2090021211bbc004542370c0184804501e6240084832a180209051090022a079bc004240f30c018a81444801090145b0021a0288600c34092801b3c004440366c0104806c18004900bd6001920147c00444092800dbc0082401b6c028a8036780255006c3008aa00a6200c24014ac01e08029100289005160099200a2600c2400df802a4801b180141001b3002a21f140a8804030006a81a80800a3800cd000ff0012a0016e002540021c00c68003d802550006f0071a0007e00e44000cc02a6800168028d000270151b2fc058041404112fc0300a165f8050082cbf008010d0106008225f8020182cbf00204c579801402120690038600821a94090142b5280a040d0164352802050503082d901200895b201404120490068625f81204894bf0140a0a97e0082b34f3005008496c81203092d9014081a5b20081f347980501088798120acd0f30140a0a05cc0f30040a0a1bd820082437b03008486540202150a2028022a01140a200c0212040c08dc24061211b808082402280f30180424195010106828812021505100c022a041403cc240e1a07980808240a203008480a2120215008a00a2020109020a006c12021100d8040412011401080051120105008704008a0314006c24062200d808085401442008a80c5000d89008882c502b200031c83434005a200868007ea010d000fc405220016c80654002d100ca800362015100026406220004880c441828000408383400063004a8000aa005500012c012a000168033400015002680001a005500864458000809798000020a0408020235280005010304016116c80001c080c30141008044bf0000c02798000041402180608018216c800030100860182008083cc000100406180c48020207980007c1008a0182032a000100808300a1016c8000814081011b8000c1404100304065400040201140384004101440001008085002180708020201e6000401020400c100a20002008083010100404014400080202520004540228014800f300078a015400880112002880004280120021c0016080c5004200348003600078a0404001b0008020e140c0801a30006307502804401618002880141401980284000fc00802001b00181415980a84000b40120202cc0202000360068101aa008400198000900081403a8021005e6024100009004808345004200003c046340e980003602224021808080001500202084c0000f0030201140306020200002401808000300209008801d301c1000006006040220020c00002802120d14048803430e210000048dc14061000003804140a9800002802140618008800000c010a050c018400000201050206544206208e000⟩
def w19 : NamedWitness := ⟨.typeQ,3,[8,10,14],[3,3,3,3],124368,[690,456,186,288,0,0,0,0,0,0,138,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 16 452 0 0x277c20008a7cdb44000d8fad14200511f5518400a23e5c248008abcb69900115792b620022af205c400455ddb770008a79d0ee00114f0b2ce000a9e1149c00153c1873800b7781ca70016efa35600016a746a30007e5e8d220017a9ce7ec0003d79570c001caf2ad4000cf5e559f000729cab2c0087179563400c32f2ac2001085e5572004aabcaad2006fd78a0180004af64eb000454ec9d4800fcbd93a6002117b2746005ea758424006c5ea664800d8bcb4ec001153969d200422f2d39e00395e5a73000fc9cb4e4800cd30036b4b4e3002893969c300392616fc800154c2df78004898095520078f898800010af63a40003326c6dc000660d8470000cc1b07300019835e940003326bcbc000660d7030000cc9adeb0001983454400033168a1c000662d0af0000cc5a143000198b403400033167ffc000662cf6b0000cc59ebb000198b2ee800033065d64000660cb9f00006c197230000d832c6000024065854000480c9b900006c193570000d83245c0004e06484c0009c0c87500006c190cf0000d831f4c0004e063e2c0009c0b4f20000cc169c90001992b56800033056a6400066096920000cc12d0900019823be800033047764000660d1ab000060da34f400199b469a00084368d2b000726d1a32001c8d9cfd8002e9b34eb0006c36557b000e46c6e6c00078d8c89800049b168b0000f3570430000c0d93af000e4db274f00199b64e92003936c9d0c00e46cb4ef000ccd8dc12003d9b18fa40009362ce4800f66c4fa900024d5bf9e0039d3119540036342dfa80039685bf200060d0b7de00169a16fb60019b42df600084685bea80072d0b7d2002f5a16f9e00393414a78009068292b0001ed03e1600025a0543c0048340a758000f680acb00012d01c8a00795004a4101cba007872072c57982040145ad4a40806ab52fc810084681cb500368104f2480370201389001ac401f9b23180003c063c10000780bada0000f0d54cc0001512a4880002a0544000005408018113ef000240080183139e0000244a69a0004bc138f4000228230180002a0456100005408a200000a8100a22097e000378111b8000151a20e80012f069e5c000c00cc338001805004e4005d122620000ba0c4b68000b450003400ed122548000e40c49b8003481891c000690b11cc0011d06232c002524b57900031e16ad70004982b6ac0008e9400d90014444c9200069c298ee000360530980039c4a60580036052e3200027025c2e000930479ec0010e087e900052e90fb70001b121ecc00153243d2c001b02877d00015090e580004c921c7a000f1a433e40001b485e80002ee90bb5000294a173400007842dfc00048284a40001989092d000354a0d8000087241a94000d5480d800003c997ed80084db2fc900007b622ff0013e6808a3004509117b000900408b9911768006f1622db000c36c45a400330d88b2400a21ad4d18004235a991001686b5292001ecd01a162d9c60014415b2b400391a981180037b530110022b6a5fda00426d4bf6c00295a97e4801f6b4b69100168696c92001ecd1e6b400391a1e8880115b43ced002136879b60014ad0f32400fb5a16d58003db428e3000e4682946000c6d0516c001f9a079c80018340a3b0007e680a3200060d0141a0078600b425013ea0076200510500c18001c0a01758018114018c8016c8009a84026d00152080399002130017108040200b955005e8000c8200ab000511401290041a2801c20013d5002f400ef82003f0001154007500020080db229c448003c0d38830004ed88b1200451a0384c88b0f006d83116120061b622c1801b06c4581806a2d7981e006cda0ab0c6a51e004812d4a36011d35a941800186b52818037ed031862d90f0015c95b20f00391a97e3c03fab52fc6c02fd6a5f8780426d4bf0900295a97e06025b34b646c023a696c8300030d2d903006fda3cc1e0072343cc6c02fd68798780426d0f30900295a1e606025b342d90c00b768510f000fcd0a2090019aa0f3120033541447800906806cf00349500d9b0079920061400bd6000f920147c005524028ec001848036f004809006db0112aa00a5600515401488016c48028b003b410037e00bb92006f60154240072c027c083f65015aa00035405edb40054c001a6800a380100d000cf001c1a0016e0038340021c00b068001f800a8d0002700341b4e2030033169c405012f6d38804063c9a7100402f5b2fc030019b65f805012f680ba325f80200364cbf002017ad7980240f49a1314c6a502406a92d4a02805bb56c809047a6a5f81218a2d4bf01401bda97e00802bb4b640500b7687981200aed0f301401bda1e600802bb42370901a1681e61204ecd01291802e920109400d8240a38a0144480a22401b090288483cc50229a0395ac0018e415c0a00318806a343dfa80004087ef3407b180240888b0000b10a0084c027c43528000a141011d602582009f08b640000510407b18063c8031e225f800108010045616c8000f00100f6600ff2008b883cc0001f8040be9802dc8030020798000fe410006a004b3032a000426080c1b004c9016c8000d51402a180390808dc000330a01d4c0654000840205e880132202880004a410012a0058b00e41003b4403cc0010982000cc034e4001b100a20002e8080e13006a880288002eb0407e9001e6001671403da805608015e2005100017410087000840204094042e4001b0005b45001c2000d800a8410624a0309403fa18003183fcd84005a0024e6800a2010f4d02846025210003f002c408006c003e41083460005a00d68102b0601b910001b00cc00803f30183080009001dd04227180004807650400084006a687e65009c2016ecc49bf40000f0add0105de60000d800309009a6018620000540210080007808a8d0236602b82000024042608016300001800b4082ef300000c04b008bd3502b6a0000048597340000500b26800002027cd03ae66208a36a148aed80⟩
def w20 : NamedWitness := ⟨.typeQ,3,[8,10,15],[3,3,3,3],1702128,[11036,8734,2292,2276,0,0,0,0,0,0,2282,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 20 310 0 0x9df08004741f39590004763e6da20011d07cd1240011d8fb2e150023aa7658ca004754ecaad400006bd948280000d3ad1420023a9f57a04000033eaa308008ea7d4a4100000d7973f50023aa72e48a004754e5b4d4000069cb5c280000d392b620023a9f205c4004753e36988000067c58f100000cf76ddc0023a9ed3ff8004753d6b3f0000067ac3ee00000cf3a1dc0023a9e5a7f8004753c783f00000678ddee00000cf91a5e0023aaf1e3bc004755e32578008f4bc506f0011e9775cd80023aa6aedb0000034ce4360008ea98d56c00000d30bea10023aa6179e2004754c2ed0400006985cc880000d3061ce0023a9e09b1c000033c0e538008ea78128700000cfb275e00476a764e98008ea5ec9d24011da9d93a18000253969d500001a72d3a4008ea5e5a73c011dabcb4e180002578dc12002392f1b81e00d685e31f48011c8bc63e780477978c7c3006bdaf16724004725e2ce3c01ad0bc4fa9002391789f4f008ef2f13e8600d7b5d9a178001a69abaaf00152d357549002a5a6aea8600d7b4ca7178001a698d4a480152d31a943006bda616fb0008ea4e73c0600770bcd340c00ee17a7cd00020d6f123800000a5e22c5400176bcbf00c0106f797e0080e23af2ad400052f06559f000a6a0cab2c003874195634007118364eaa0000326c9d180000c4cb4e300001898dc12002389318fa4004772631f3c000044c63e30023d898b392002389313ea4004772627d3c000044c4fa30023d8966849000699253892000d3246a57800a964b53550020d416a520404739a97e4080ca7340f39a801b408110f24029010075c481e7350006b103cf06a7de00011d0998670002411313100000141625480000144804712224dc0011ec2c46580035a856ad700023d0299240008dc05309800119e0970b80011e890fd2000006921c7a000c95265fb60046122c45fe005c0c188bd80164e031176803bea0622db001ee60c45a400d4dc10209624459201636816a6440086e0ad4b6800ad605a949002bee2ad95a003a3cd4c0440260f8a97f6802877052fc900d66e096d2200437052d9b40056b025b248015f71479ad001df2287a2201307c103d506079da00273c50f3240359b9a16d58005463403de000148a80654001d285008b80054b020100800d571401290001480c458f0011e8900170644589001dd69020e6644587805ed0188b0900b27831160c011cd2622c0c057c048158e31a94780666e4b528d80651096a503004191203b52c5b21e008ec12b641e0110f2419f89897e3c03b67252fc6c064e26a5f8780886c94bf09004111297e0603b5c24b646c03288496c818020c891e60f00887921e63603271043cc3c0443668798480208810f30301dae1216c9e000da342d90c001b448510f0011e9500d9e00f09aa0147c00cf52401b78034caa8036d8032a550037e00aee12003960050484315f28122ed0001aa0134e9a0028e00107b40021c00c49a8001f800a8cd0077064bf00a0239c997e00403021a02b26c79802401e00a0d018c6a5024181c92d4a0280b10356c8090357a4856f0312fc0906fef4a5f80a02918d4bf00405e81a5b20280b10343cc09017a0487980a02918d0f300405e81211b8480819340360903ce6a805112032549006c240cff12006c48082024252a2816a3d009c126000c722ef9450d448a00010220790d0109264458000e114900835601e7d21a9400022c10838a22005fa48b640000063840ad3180b7748023b6225f8000c0e410107e60016320b6400054ac082bb320798000328e0815b33022c7101e60002a560432a00035a248104b302d90001df64846e00047749011e26032a00023b09008f4a02880006b24901056a00c9530071d90023b0403cc0008eb0203281402880009518a00edd4039d4600a2000747010002e400798006aac5011b8a00510008bc09008700046f82023714050764001b00032545001b000d5f9216aa140917680158e30006304d4a22828b24023f51800288025aa1407b898001f8004dd140036000d2f6834704028e5180016801a0604041c98000d805e7b04003528133c04000480054c8210dd9008e8c60001201acd810ce60a0110740000780efba682469300006c0741c48111430000540138a08000780c728d007428011193016c91000012011d6040640200a5b6c0000301ec3821f4d3408b40805fc63195311000004a1a111400005017c668000020417ed045da64c9e520c66909c7b500⟩
def w21 : NamedWitness := ⟨.typeQ,3,[8,11,11],[3,3,3,3],1808394,[12300,7764,2268,9180,0,0,0,8382,0,0,0,0,0,0,0,0,0,0,0,0],unpack 21 156 0 0x97740000b10197590000b10196300000b10196150000b101922e00018cc1921300018cc18fa600018cc18f8b00018cc1a35cc0004d45a34d00004d45956a0004c8c195658002e5c1b275e0004d49b274c0004d49969d8004c8c1969d2002e5c1783c1800fc05783c1401668576f81800fc0576f81401668559dc1800fc0558981800fc054fbc08001e054d3408001e053b7c1800fc053b7c140166853a381800fc053a38140166851d1c1800fc051bd81800fc0512fc08001e05107408001e0588bb40074e85038df11a9a300330605a96d0005491530230056d914b66d0005491423d3000433d403c3000c035622c3c01e0305a947807b7225a943c00612052fc78057a2252fc3c000c924b643c00612243cc3c000c9242377800433d40367800c0354006a806ccf541278086a50240c21050096621a940601470140036c86a50140e47856a500c02ec8500b7621a94020393615a9401050dc141c32084bf0240cdd454bf0180058854bf014112d494bf00c0966054bf0080dd8894bf0041ab0892d9024143709006fc20b6406016da14b6405039f924b640300bb224b6402044ac14b6401050dc243cc0906ac2143cc0600162243cc05044b5143cc0302598143cc02037621419db880f300400d50508dc2401f9f508dc180036c508dc1401bcc508dc080136f508dc0401f9f50022fd01950900b701419506000db141950500379d419502009b72401bc14065404007bc503cc2401303503cc1400294503cc04026049014424013035014414002945014404026045000fd802c695000fc803e215000204131895000168009a9500015801b61588b0000097856a500003e34500bb5216c80000bb5140afa4802cb2112fc0000ff304b640000f8d24798000176a140d11c80f30000d11c50b6400011cb508dc00000135065400000135051000014e9503cc00071ad5028800014e95014400071ad500a200072f15006c0001db35003600090a3512bcd500e5bd004b27300063006f5d0400510010a454002d000e7c14000900636c144af3540396f4012c9cc203eb200007815483040006c010a4540003c00e7c240000c0636c240a62140000240d2c0d024e1200000700ad11407740c021e72000005021e71406c54800000c0879c50347a300198c80000040d02c508ca3315ed2488645a10109800⟩
def w22 : NamedWitness := ⟨.typeQ,3,[8,11,12],[3,3,3,3],88696,[614,358,128,256,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0],unpack 16 425 0 0x59a60000341b3310000683611c0002016c1cc000402d7030000805adeb000100b2ee800040065d64000800c9170000801921300010031f4c00020063e2c000400b4f2000100569c9000200ab56800040256a64000804969200010092d0900020123be800040247764000804d1a680008059570c00198b2ad400020165596002662cab1a000cc5955c800298b64eb0004d065a76000c0480f341a9aa801e66851d5003cd501e66047b500400101e6a00f34003ca801660d9dc1000805b3b8180998b67702803316cee0200a62d2e60800805a5cc0c0100ad2185008015a430401002962614020052c4c100400a1981c002014059981981b0080143303500662866064014c508f4e40999a07c9c811334099a001e1c800d15e60810080881a641a948101e6685110202cd501e6a006d020100906b28000d620b64dad64000100b1e080002015dbe0000400b1fe000180554cc000200aa48800040153ef0002262a69a0004cc93a38000198a71e80001314c060000264976a00004c5180c00039822b08000401451000006628073104bf0001800883a0004cc5a797000100b1310000a02624dc000400b56b80018094c92000598a984c0012605302c00080297190001cc12e1700030023e70000131440200009a087e900030050f660007c821e9600040243be80001a487548000b450e58000469200e840e3d000398216fe00033042520000e608496800068906a50000d020546000930406990036000020165fb6000402c4634000ccd88bb400500b1172000333622db000cc2c45a4004cc588b2401500a0235002666353460034c56a64400ac9a03cd06a5b400301ad4a4802a0156ce3001e66ad95a001cc501a6801b33130230005a2a6022009fcd4bfb400e30a97ed80026152fc90078c296d4600198d2da4400ac8a5b368015314b6490054028f35a001ccd0f48c01100a1e888027f343ced0038c2879b60009850f32401e31a195d8006994021681471800833405b280698c03262047a6000cc10516c0011ca058d4024c601f2600398503ce400469a051d800239405190011a680f35003c300140880734003690001a080735002eb00140880522001cc1009b40010020109800b35407d994e21e01c4069c40c03a4681a02222c3c023e081c64222c0c00180815cc008198d4a3c027f85a943c053e4b5281806b09007242d90f0018015b20f0089120ae500552625f8f001f014bf1b00261a030d04bf0f01910297e1200cd342362097e0600ff04b643c053e496c81806b091e60f0089121e636004c34010200b4c80f30f0079021e61200cd443cc0c0ad6680d3a037b3000e6086f648022b50b6430044c21443c00c65428824001548023d02377800e60846e480012108dc30013020f312000aa4195240009081035003678001248036d800ff1006c30080120036c006c242f628221500e1e6000d5042dc1000b70020620004e00c6b69c40a006668026c29c409026528080429c40500406d3880800ccda7100c0331b4e2010133369c40102b22cbf00c008056a502c0330a0733004cc635281201e656a50140a98ad4a008159356c809034c8ad900a01cc54bf02c06c9a05e7007cc625f81204fe50026825f80a06ccd4bf00c0131a97e00827f14b640b00cc696c812056452d90140a99a5b2008159347980500e628798160364d0f302413f9a058100f30140330a1e6018026143cc0104fe286f60c0180d0dec080300a1bd8080261402028144018040240d3180200808dc240068a11b80803314020280f3018040241950100662828806003550399a01e612059ad02880c006aa03cd400d824020220201400a2240398a03674006c2402cd2006c480b3140063a00336829340006390a4c6800c680066d0018cc0199a020100018c80099a0031880acb4003f9015968007ea00ccd000fc40565a0016c813fb4002d500d968005a6004d1000b4409fda000dc80acb4001b50066680036202b2d00026409fda0004a806cb4000930026880012204fed0c58a0259400008105b268000ac00db500015401ce2004d0004c6538800088050026800f33222c0002a628140200d308d4a00002004049a002008040c22d9000020010066801133007690104844bf000076820498c2d90000f00a00cd001726000d20149883cc00000d0403320074cc028e40798000ec850b64000f00a0180c01534046e00015a5000c6032a000568501814014c9014400006608013500101805f2802a1201e60004cc101f4401440005185034c6000d200fd08028800086040132001e60007a14059a801cd001c04011310028800080080e05000ca000d80002714076a80519001404001b0006985004c8003a10006c00140080ed5022f601130c8c922000c603864100b98027930005100274280f330003f0052628006c000a710072803b930002d00634281f330001b002a62800d300012001f22803940216180004802f414000840259689eb5015fa00b48c0001e0dd40202ef0046360000d804c8904d8600007800d01008060338200002400aa08000300175100b0803c53000610000060179040000b03cc683335014320000048359340000702e6280000a0798d0100600000604cc5030c60000020600506f26616c221258836600⟩
def w23 : NamedWitness := ⟨.typeQ,3,[8,11,13],[3,3,3,3],160890,[886,546,170,622,0,0,0,556,0,0,0,0,0,0,0,0,0,0,0,0],unpack 17 215 0 0xb34c0003881b33100038819630000098196150000981922e0001641921300016418fa600016418f8b0001641a34d0000145956a0004f0195658002941b2758007e09b274c002941969d2003049027641a9aa801ee840789408f6a01160176f81400bc53a381400bc502655023d390210140cf506a5204053490a2204023498f04000294170a40000ac954cc0003ec552440001c454fbc0000985180c0002a8115840001c4188bd800150188bb40024c588b48000a4188b24001c91002fc00e4246a68c004dc16a5b4002bc501374130230013704b66d000af140297400da1028e30004984040d408f4c01514500aa5003c3001934622c3c00c704093306a51e016d416a50f000f89049940039c84bf1e0003e14bf030037812d90f000f890f30300378908dde00200900d9e006ed51096503af50001aa00840d004ea1a940b017e9404c90013da1a9409031594004906a501806ec9013741a940502b515a940300b3240155001d0a1a9402025794038900087a1a9401041b94078484bf0241a2054bf01412a054bf00c0a0054bf0080df89005e412fc0106f414b640b01cd24b6409058514b640601cd14b640503ec14b640300b324015502d900810a052d900416145005e403cc0906f4243cc0504a8143cc030280243cc02037e24017900f30041bd0508dc2c012a50108500a12808dc2406ec508dc18012a508dc14033a508dc0803d2508dc0405e29065424045c506541401b45065408024c5065404045c500bc50072c803cc240b30503cc1400d0503cc040378501442402c050144140018501440402c050087080200500510801549050250250f002ba300063909fa14003f901d73401550000fd80338d01bb40003f2010734003f100ebd4002d9017d44002d2002ed4002d1017d44001b900ebd4001b6006754001b201e9c4001b100ebd400099017d4400091017d44127b403044000081027734018b400017c0598d00016804575000158065550000f80167100009800e15000054011710000340117188b000019c5005f41a940000f9156c80001e0140a29000f2200c2c44bf000045c12d9000056051e60000780502644003f080f300010f850b64000354508dc0000ad506540000ac505100003d8902a42003cc403cc000298102880003d8501a720051000296140288002ff5400d80041f5422c1411b0400ff4c0018c0c95c1001440078d1019f40002d005c1141335000024006105146ed00fd100548318ac480001e06638101c5400006c00aa240003c00c64400024000b440715000003010cc903cf400000903ae340187000001c0a5c503a1300000503411400b9000ff300000302fe140eb8c00000410cc5088031e9388c429100dac0⟩
def w24 : NamedWitness := ⟨.typeQ,3,[8,11,14],[3,3,3,3],475206,[2574,1866,704,1048,0,0,0,320,0,0,700,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 19 330 0 0x28f230005793a3bfc0015e4e8eb70005793a3a4c0015e4e8aeb0002a979df080015e3e6da2000578faf9c2000aa3eb450800830faa8c20020c3e5c248002b1396ee2000ac4e5b4c8002b1396b82000ac4e4ad88005797902e20015e5ddb7b800578f76ddc0015e3ce87b800578f3a1dc0015e3e322d80015978a036000565c1873800830f0394e0020c3c2d1b600848f08bed802123da7240002b13a34d00035c4e55a8000d7179565800ab65e558d001ff57955c8008d95e373600064578dcb4004905e3226000de178c874001875e320200141178b458001915e2d0d00124178a018003785e27fd00061d789f88005045d9a2b00092d3576a8001504d5d6b0006f531aaa8001504c6a6b0006f53b3b82000a05ecee06010757ac2018015f5ea66060057d70cc0e000a04c330360082d3989d00000f5e22ff000d3f788b900006d5e22c54003f9788b09003655e9c4060017f7002a88b1d200000216c6dc0002b05b08e0000ac16c1cc0002b05af4a0000ac16bcbc0002b05ae060000ac16b7ac0002b0597740000ac065d640002b01973e0000aa065c8c0002a81937200000a064d5c0000281922e0000b606484c0002d8190ea00000a06433c00002818fa60000b6063e2c0002d8169e40000ac256ad00002b095a990000ac24b4900002b012d090000ac0477d00002b091dd90000ac268d2b000ab859cfd8000251669d600009459570c0020016559f0008005956580019b16558d000be05955a40077d163736000be458c8980026216321d00116458c7e40050a162d16000be458a018002621627fd001164589f640050a15dc16000478558a580011e155d740005405575ac001de155d62000afc5575640050a14e916000478529cac0024b146f9600047851a9d000150146a6b00077851a988002bf146a590014285b27580006506c9d30003301b27490001e065a76000aa81969d5001fc065a748015581969cf004a80631f3c00018189f4f0000605a9aa800ffa100e95400f2a0050306cee05002cc5b3b80800b31697304002805a5cc0c00a0165fe3400280597f8cc00a0143303600848d0cc0d400b31433032002cc5002b0c0528d802be140a83600da8d00f83400f0e407c1169c480002809a711f800b324003b5003681018a894fbc000004069e5c0004d0189880001021625480001785893700034e06232c00150014c92000214243f4800075810e580001d31438f400074c988bd80076c0403a33004681222ed000a92188b6c0057a0622d2001818d88b2400b1315a99100145856a5240017f04020c316ce30004f654c04400852152fed0016d654bf6c0005704014eb12fc9002a3652da440051614b6490005fc50f44400852043ced0016d6d0f36c00057143cc9002f70500a0b40a38c00171b40282d003c30017da500804002228400bd001e3e1a7112004d8a622c48020ae188b0f00e678622c1803a90188b0300f3804050730056aa1a9478000f41036c4c4bf1e00053052fc6c0211c94bf0f0041fb4085f212fc0c0098810f31b00847343cc3c0107e90f30300ac1342d9240010090a21e0033e5404a8800008901115400d9e000c22401b6c0132890037b0009d241b6c500d9b40006a8064bed001530005e540051c00e115a71018036a269c405010a4500b288a710080162169c40101250503328c00b7486a5024081d15a940500204504d2cc00b2884bf024073f94b640500204d00d82406da5402889005789006c24057c540ff250123740006390f2a2d0bdf94028210041b4c00020428892401333222c000301850003cc0088286a500009828405b1200745916c800009aa10108cc00f9e8021d244bf0000ea104b640002ec8102d5c41e6000040a0407f93006de103cc000412410b64000918140132500112302370000ad8906540004fa14039120013210144000118c100255401824801278403cc00065d040105300a200020849002454014f4c0063840144000a3d0400c920010d1003cc000d78101051401280800a20004471401b0000801500f59401e148003600072c14012310006c00107c1030574034f900018c01abc340c7cb00051005880501fb0c01c144000fc000ca04121130002d004d08102710c0006c014de04007dd002aeb000120025cc500cc5005aeac000240177d042caed00c0f400cf330000782854490054900332cc0001b00c2c240a6c300062200003c00b00100263400008c000090103a240001800b595014190030b8c00003010e3041efcd010c540150830c2e9200000937194500001400c234000010088cd03514c186f0850c604849e00⟩
def w25 : NamedWitness := ⟨.typeQ,3,[8,11,15],[3,3,3,3],3660,[28,16,6,22,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 163 0 0x4b180000c19615000183245c000406484c00080c7d30001018f8b000203469a00010655c300020cab5000301956580028364ebc00106c9d300020803225a7480060b5355002016a52040c92129000032424b40006483600000c906a500018b1176801515a9a300022b52da004454bfb40070a5b368011143ced001c0c4587801c907843528f003416a50f0019297e3c02d252fc0c010096c87800c90f3030040211bbc007240367801ca81d5013a00035400e341910d4a0480c1402d0d4a0300795a94050264b5280600c9029435280403656a5004140a0d484bf0240b0a97e02818152fc030202a5f80406494bf0041a8a5b20482814b640601a496c80a04c52d900c018a5b20102224b640105048798120d490f30140c0a1e601810243cc0203228798020d4508dc24049211b82803142370200c2846e020245065424048a0ca82803141950200c2832a02024903cc24039207982801140f30100e280a21201c5014414008a0288080714021c2004280288400d501aa026400063905468007f2060d000fd803ea0394000fc8089a001f880c54002d901aa8005a400d5000b4406aa000dc80ad4001b2013a80036202b5000264072a0004880e5426a804d002660001020d8900017400920002d009d40005601ca8000aa00350000f8022a000130025622c000042b52800034500242d9000040504e425f80006452d9000068a3cc00011140e101e600024142d900014a846e000109065400022a0a20000c54022806c803cc00048a0510000c1405100050480510005d5003600112a14140708000c60038d001440140a0016804e14001b002c2806400009010028a8500f200a8c23240000f04dc10001b013120001e00e2400024012482c300000c0344816500f18000048e124029000003816140d980000281b140498010800000c0b8a078c00840000020745086620b223a883b00⟩
def w26 : NamedWitness := ⟨.typeQ,3,[8,12,12],[3,3,3,3],317118,[2304,1350,546,1092,0,0,0,0,0,0,138,0,0,0,0,0,0,0],unpack 18 520 0 0xb4900002220da3a80011116cd300006a8366620003541b08e0002222d83980011116b81800088835bd60004441a6a40002220d3448001111690700006a8348020003541a15e0002222d0a1800111167b5800088833d76000444197740002220cbac800111065cf800022832e46000114196300002220cb0a8001110657e800022832bbe000114193f900008a0c9ef000045064dc8000228326ae0001141922e0002ac0c9098001560645c4000228322ac000114190ea00008a0c867800045063e98000ab031f16000558169e40002222b4e480011105a280000888ad10a00044415ab40002222ad4c8001111565c0000888ab2aa00044412d240002222968480011104af80000888a578a00044411df400022228eec8001110472c0000888a392a0004445a35600019e6d1a8c0010b368d340010f9b469100096cd956a00008a6cab08000813421b7000068b64eb00033cdb2752002166d93a60021f36c9d18012d9b2d3b000114d969cc001026847b5001ef3403ca801112210aa4801fe908f4e40225681f27200e5b403c390296620175c80325108de040213681e70200e2b40368102966201480803251b13000022248021c4afec0004ce0d6b20002ee0688000004eca0013a282f000133833c68000bb8192d00000510801b68918c0003302c8240000452405d64478200004815d6d000102d2dec000057016e1c0001b64b66c00015c05ae500006d8ac7f8000774961740005dc0af7600015c1571900006d82a998000ffc152440007fe0a8800003ff340216227de0006f30539e0001368206181134d00002a02019b20e3d0000354a65400005709315c0001b64980c00015c04bb500006d824e78000570124b40005dc091160000db047e900006d8a30180009b4115840007fe48a2000026d044bf0003360223700009b4503181020e80000f01a7e80003ba2d3cb8002d79662e0000ee8b30ce000b5e18988000aaa0c4b680008a062548001de83126e000e9a1891c00077a2c4808000cf062398002010b119600045016af200008a0b56b8004f985332000080429924000fa214c770007d12a62e000145953098003054a9816000ccc12e320004440970b8004f9944020000030a1fa4000bb810fb70007d1287ce00004b043d9800288021e96000ccc10090101cb000064850e3d0008374804da80d140002f728064880cf9000513285e800032a142ed40020dca16fe0008fa1001f88129000075c100c910125a0003de1091200023a083f4800169a4019e403600001d7041a9400144c2087000016e9040200074d081bd800003040d140002402006c200bd0000360a05b2000906902a3000483080d800014d065fd10003e5b2fd6800198d97e48003ff6cbf12004413622f6000565b117680055f188b6c001e36c45a4002ceb622c9002aa9ad4d180106f16a644000f96b52da001b7b5a949002209ab671800bad15b2b4001926a6046004eab5301a0000b5a9808800a5d14bfb4005016a5f920065bb4b6910003e5a5b368006df12d9240088268f35a000c9443d23001ed9a1e8d00005ad0f4440052e8879da00280b43cc90032dda196200016ed0b6ac000516851c60002d34088e6047a6004111423c10011c9a11c1000642d08de400707683cf6000b53419a1001b8da0cb1000728d06564006286828b600136b40f93002695a07ae8006aad03ce400a8568147600237340561000b05a029e800868d014ac0029c680a3200542b407da800786001560403b1000cc220195000ee45011ba001830000ac501fd2001758003b4500a44001508804da00164c4022e0007c62011280023d10084c008f8880402000eec401b900022a201ee40017a000450a00ab000a8d1004ec007928801c20012a4400bd0006a22003f0001171001d4001da8d388d8007cb69c43c00331b4e20c007feda7103000f96c4589000acb622c3c00abdb11612003c6d88b060059d6c458180190b5a947800c85ad4a36001f316a50f0036f6b52818007cb56c87801519ab641e0032514bf210002d6a5f8f004a2c52fc6c014b9a97e1e00a02d4bf030052e896c8d8007cb4b643c00dbda5b206001f311e60f0019288799080016b43cc78000b5a1e63600a5d10f30f0050168798180297342d92400139a03f63028878003c120810302377802449211bb600358d08dc6002e56846e180386341e624005a9a0cab600840d06546003586832a180315b41447801d4da0a212004dad03cde011af681e67801aab40f30c02a29a05112008dcd0144f00436680a248014f340510c02a29a0024400367800ab0201b360031b100be2008d44808dd000bd60015c480091000a3e0026a480511800a7440222c0048e2011040005d100876001f18804398008f4401b780064e200db6000751006c3000888807b90005220017048028b002a34400d8c0094a20036c001131001b3001d88835590001aa02b986800c780062340054c00819a0029a001f4d001470058a68006780103340030c000f1a0016e00724d00087000fa6800210006234000fc01629a0006600724d00027006e86d388120037b69c4060096e34e20280336da7100c022e6d3880402a7c69c401031edb2fc04802acd97e018025b6cbf00a00cdc65f803008b9b2fc0100a9f197e0040c7b68253906a502404356b5280a019535a940102d9dab6404815a915b201400c38a5f8120cba352fc0500fb6297e0081d10d2d90240333696c80a019534b640102d9da3cc028018710f30240e88687980a01f6b43cc0103a21a144048001850085901440180558501eb5811b8480030908dc040195680558807980c0216282881200acb40f30902ec9a03d6c0029a4006c12014d1403601003f2201444811591006c240a028803602005bc400d8901d5a2110a40006390ce71a110440000810ce71a01924004bc653880002f704023d800978c97e00007bc080193088b0000a986bcc00000901401026013208002108d4a000212410040a0044420088822d900007b30403248014d6c026a1004d4112fc0003e582004810f3000002402025e3002ca40059442d90000d9e080774c01a11003421079800037f82043b300f1240798000f030400f06016d880b640005e628510000009340102600be88017d0811b800033c100c3180ca80010981027610043510144000174020169b00a8c401518403cc000cba081428802670805100006781015b58042f200864200a200055b0404a4000ab02021c0005589012f2001ed2003cc000238a019240086e401194400a2000222080438003780400ea8005808006c00031a2814350020310006c0010185000ce000360022681026a280d534000630097b1a002d00206cd0001a000288025b8d028998001f800e701000d8002d48809d10061b9800168001ec10006c00eb0680805000048000f4680d4d006349800048001ec1000210103668111140aaea00b6430e2ec40000f082fe040006c04b89a0596300005401098200024005a91013a200c37300003c003d820001201d60d0100a00000c001e8d01aaa00c67300000c003d820000580da8d00002806d468489140664a014193000009418812000038062450042200000280b3cd00000c02fa6808650000004046868024d004ac984d5e22855423aab80⟩
def w27 : NamedWitness := ⟨.typeQ,3,[8,12,13],[3,3,3,3],135280722,[708390,434262,195360,387570,0,0,0,189060,0,0,116592,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 27 370 0 0x25cfd40038ee1797245000e3b84da7ff00038ee0f2d3fc000e3b84e13f6000127453483d800049d14ed1680005dda53956a0000d1524c00774f5ac9d3001d94fd3b2746002301f4e5a778002de8f7969d200338b25e5a73c0049dc578dc2100447875e37048002e2d978dc0f0023c6d5e31f84011685d78c7d20048b405e2ce8400eb6bd78b39200447875e27d840122d01789f5e00280265e27d48007809d789f4300301625d5d5300057565329c4c00119a04c6a530005756530eaae00035dacecee08005c5093b3b8100753ea4c0319f25acee03001851d3b3b808037b395d9f2040099dbd32b081002676f4c33038005c5093904800005b57de22db00051e41788b2100242795e22c48005d151788b0c00797b25ed2400005dda49b4750001776926d0fc0005dda49b34c00025b2106ccc400096c841a41c0001ffef0690040007ffbc19630000177690658540005dda4195fa0000dd9106577c000376441922e0000e3b806484c00038ee018fa60000e3b8063e2c00038ee0168a00001776925a2140005dda495970000177691565540005dda492be00001776924af140005dda491cb0000177692472540005dda49a35600078d9b068d4f000dac641a351800013a4068d34001267861a34ac00076200655c30005940c1956a0002fb1106559f0006ec8819565800459fc06558d000922ec1b275800338b226c9d3001336b09b274900887b826c9d1801805ac9b27430040f08265a778001bf3698dc1e0023c6d263704800e3b4498c7e100031292631f7800f460e98c7cf003d183a631f1801431f098c7c30030162262ce84002676098b39e0023c6d262ce3c008f1b4989f52002ab192627d3c00a0098989f460050c7c259a130004668096684900069d2255d524002b62c95754600339e1255d50c00c0588929c4900069d2246a524002b62c91a94600339e1246a50c00c0588988ca400068af4428ea800985201005f640c08f6a004c2900403ca8005f6411a5cc18017142259f204002e26092b081000b898243303401d4fa850cb5900069b41428e39022b24c50115926c08f4e41138cc9403c39011592710dedf80171422403fbf2b0237810076dee903ce040408b4240368101e837d100a40400e94dc682f00002b1345002c01689e340000c13c9646300000284a5904800002d09063c10000953e8175b400000a1285ae5000043fa4163fc00004ace9553300005dda45524400017769153ef0000e85181007ee9484d34000310bc04e3d00000284a12ed400010fe9246030000b8a109158400017769244bf0001431849107400050c612624dc000aaca0188cb0000a94705ab5c000049d412e1700001275243f480002a4e110074a6c80d14000244bc1401d29b2033e4000912f050bd00000837c142ed400020df0509480001d29b2424b400034de8906c00000d37a041a9400034de8901b00002cc1f162323000337c9188bd8001976a0622ed000d7b63188b900010288c622db00040525188b4800379bac402f2984222c900131dc016a68c004a335c5a96d0002764314c08c001a9d6452fed00003dd514bf24001e51044b66d0002764310f3b40000f75443cc90007944110cb10006d73d142dab000beca810a38c004e93014042b32b023d3002d91265010accb000f0c0010da61402130001c2eb1002f400071e3c40099d83222c84005acd890068670c88b1e003eafc2400af983222c480088e6c90068670c88b0f003eafc2622c24023730c901d12d0c88b060068bd42409eb6e3222c0c014a8ac96a51e003359745a946c00fefb316a50f001515dc5a9418006254b16a503003fbecc52fc780107b9314bf1b00d1a9f352fc3c008eaad14bf090009295c4045ee5412fc0c011735492d91e001515dc4b646c00fefb312d90f001515dc4b641800c4a9492d903007f7d9343cc78011d55890f31b00d1a9f343cc3c011d55890f3090009295c43cc0c0346a7c90b649002b7c534059d6db0065b45a02377800f62c4108ddb00072f7241956c0037644d03cde00dd4ea240f30c0075348d01443001d4d23405d34840036780098520100d9b001ec51440360c004c35d100bf1001118584028f801513a5100a230013c9b440222c00b0f0b1006de00765d6c400df8005f2f31001cb001ae7ec409da1c501acded40006a804ab2e4d000cf00186c1440021c0029e1110003f0032882440009c0037409197e01800a498c65f80500b4abd197e0080078c024005d78425f80100b4fc096a50240d2f7845a940500acd5314bf0240f3a2c452fc050091c3914bf00400c9f344b640500acd5310f302400c9f3443cc050091c3910f300400c9f34437b030060a8c90a202403e3eb14053f973023709034e7509028101cc03cc2407d03424053f974003609003d428500a2240358d44401b0901999a5100362402e6f8441497ff5032cb834014544630006390617d785059824900002042884d4340007a000a101100d2811097e0000126422401c411c0000b2b3222c00017b9b090002cacc6a50000aef0c040459c7c16c8000140c8810103be500156d14c00f84d884bf0000d708e0403d2d830b640001c9d7c10103be50010f8fcc1e6000015a8024057a144008e0da3003ce9a203cc0001c9d7c10b64000909fc2401daed1023700011f7841065400052b242407e8d3201440000bbb4850142d04801fa790403cc0007bc9c040a200026a7ec901ae848c0164ea4801440007365c0403cc00012769100d8000244bc440343dd400b38e9200288000aef905003fc8500192d2c4006c00023c520408054a4009bb592000d80002cc045001b000133b30416bba6502c30a6400cecb530a1bcf5100063046c18b010016800a96173404e92b4000510028e948d01778e90000b400e12f434001b00120792d00048001a8454405aae9400009004e69e4d00f21cd404d8c75006e1ca8c0001e097c3dd040200c5400e12f4300006c001d0e8901268bec00bbadc800015007275f04026b5f40139a79300003c01048ec10000900be192b40001800506d11009ad7d00584ebcc00003003987f040000a012235ed05a5d0d405e610500000241af9af3402665b4000005001f5ccd00000c010e273402665b40000010091fbcd004b6a9006514ecca3feb4c83c52d88421ab2f40⟩
def w28 : NamedWitness := ⟨.typeQ,3,[8,12,14],[3,3,3,3],601158,[3612,2220,1020,1836,0,0,0,432,0,0,648,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 19 521 0 0x28e30000181395a00001c84eb450801230faa8c20048c3e5c24800a39796d32003485e4ad8800510f902e2001445dfee88007b0f7d322001ec3ddb77000510f615a2001ec3d7b488007b0f42fa2001ec3d01c88007b0f3a1dc001443c92688007b0f22122001ec3e24d9000625789004000b75dea9b400168f3de6d0005a3e8d730003613a35600057c4e8d4f0003613a3518007e65e8d340020713008896a34ac001564c02585a8d220023713a3464006f04e55a80008717956580032a5e558d000079795610004864e557b0005e97955c8003125c009c5a55690007b138dd68000365e373600088978dcb4000365e322600009178b4e8000365e2d1600088978a018001ec5ec9d60008717b2752004865ec9d3c008d13b274c0032a4ec9d24003613009616b27460013e4ec9d0c007b17ac212002ee5ea664800bb97969de000d85e5a760008713969d20032a5e5a73c003617969cc004864e5a72400679700c496969c6001c84c00c05a5a70c007b13690cc002824cb133000a09389da50008a3e2329000871788c9e0032a5e2325400301788c92002e25e2323c00739788ba2001a45eb0806009497a9981802525e97308003617000196a5cc1000b44e5fe3800361797f8d000065c37b80003613051228037b1c0a28a009487a7112004da5e9c430013697a7106001c25e9c406010d57a7100804415c00086009a87b23e00019826c7480006609b1b700019816c3e80006605b08e00019826c1cc0006605afb600019816bd280006609af2f00019826b9c80006609ae0600019826b7ac0006605a6a4000198069a240006601a41c00021c0690040008701a15e00005a16850c00016819ed600005a167aec00016819774000198065d640006601973e0000de065c8c00037819630000198065854000660195fa0000de06577c000378193de000006064dc8000018193570000060648b80006781921300019e064558000018190ea00000606433c00001818fa600019e063e2c000678169e400019815a724000660168a000019815a21400066055ab4000198256a640006609597000019815655400066052d2400019814b42400066012be000019824af1400066051df400019814776400066091cb00001981472540006605a34f400342368d34001368da34ac004da368d220010b0da3464003cc36558d0002e8d955ec000ba365572000a08d955a4000ba363226000720d8b43400036359f44000a08d2b1100028236c9d78008d0db2746001fe36c9d0c00558dac212001ec36ab74800510da9992001ec36a154800510d969c900096365a718002e8d969c3000963637078000d8d8dc1200510363703c000d8d8c7d2001ec3631f1800720d8b39e00036362ce4801440d8b38f000363627d48007b0d89f46001c836a0120002289a8042002fa25eaa580102095c4960040824f7a580102091f89600408242817000030988caa0006c362326c001b0d88c98002433623254002e8d88c9200171362323c002e8d88bae0001b3622e88000fcd88b9f0001b3622df8003d8d88b660001b3622d6800444d88b570001b3622cd8003d8d6a6aa0006c356ce6000504d1e79800141342dfa800618d0b682000ab3428ea8007f8d00f2a002b2065fe3400168d7998e4000f3428e390003cd0528d80129340a836004a4d0117d000f0e408dc1437b7c00174d0a2204015c3423781009b4d03ce04025e3408dc400368103ae0900a404025824006b000120d001ab0003e34003612463000006018f0400008405d6d0000138163fc00009c053ef000127814d3400049e34e3d0000138d12fc00049e3441d00012781a7e80000d8069f340007201a7970003c606619c0003c0197fb00012c06262000231c1896d00017a0625480024cc189370004bc06247000132c188e6000a6686232c0018f016ad70002d6053248000ae054c2600056585302c000be812e320000cf24b85c000b58110080001f8243f480020d090f66000ae1a43d2c000be810132c80e580000091401381038f4000e7010096080d1400027c1433e400135050c3c00024214027b202f4000156c10bb50002fc142e6800060890b7f0004a00402582025200000305092d0001a4041b00000960906a50001a4040a8c000c78101b000046e165fb600047ad97eb4000f03622ff000150d88bd8004eab622ed001800d88b6c000d83622d2000d14d88b240065435e663000024d6a644002be35a949000e58d5b38c0030db56cad00003cd4c08c0006c353011000e04d4bfb4004a7352fdb0004e0d4bf2400a6834b691000af8d2d924003963479ad00003cd0f44400381343ced00129cd0f36c00138343cc90029a0d0b73c001ec342dab000d80d008acc0a38c003a81423d3000f3cd08f04000de3419a1000078d0528c0009034145b00048cd03ce4000e4340a3b0008f4d01464000e43408ce1003c3000d08100ec4004021403060011581009b40002a0402130006e8100804006de14017a0002d01005580050a0400bd001728101020ca7106000302622c7800918d88b120037e3622c3c0138cd88b0c005a93622c24011c4d88b06007533622c0c01e9cd6a51e003cc35a946c00a5cd6a50f002a035a940c00a5cd5b21e0012c352fc7801e54d4bf1b005ee352fc3c00f30d4bf03005ee34b64780000cd2d91b0029734b643c00a80d2d90300297343cc78004bcd0f31b005ee343cc3c00f30d0f303005ee342d924009a8d0a21e0071d340e3a3023778007c8908ddb0037e341956c008d0d0511e00618340f37803abcd03cc3001fe340a22400144d01443001fe340366c00f00900a3e0002a240222c01eb81006db001084400d8c005e89001cb004f6040be85011b840006a8078e0d001530041e340053400900d00147007b4340045c001c8d000cf004d034002dc00fa8d000870016a34001bc006a8d0003f005c834000cc01008d0002700880369c40600ca89a71014033f369c401006e4d97e0140285365f80100a20d6a5024137435a9405008a0d5b20240355b52fc0905ae4d4bf014016e352fc010033cd2d90140228343cc090033cd0f3014016e343cc010033cd01bd8c0a2024029a1423709037b0d05102407ef340f30904098d01291801fe240360901f80500a224035a2401b0901a70900362400181412c650151e40006391191cd00022801294425084035a03000081020889003d90007f8c97e00009000622c00020f4d003c0c008e886a50000e8e04026a4002b8300a1d216c800014341000d90019f8c01c988014e844bf000137a0401bf30b640003ca8100739001f9ec00e4081e600001d7040036400bfa30048c203cc0004158101368c0b640004e61400c03007742023700001981002d0c06540007f204043e200714101440001308102970802058403cc000a44040558200612100a200012a8101fe0c0144000cc60402124002c42003cc000bc8500cc10024d8801cb0400a20001fe04021c000228100f488006c0003fc14085e4010bc2000d80014b85001b00094204112850138040214630006302ab2850016800ab03403b4400051004968d01e30c010084000fc00a80040036000038d008d1006258c000b400060040b7c30001b0070201008d1000cd8c025f8400048001f8041b5a300009005748101e4940967900001e010f834040e400006c03500d011a0c0001500e940400048006e51005e90053b8c0000f003720409a2300002401380100289000006002b83402344014ee300000c01fe0100002802fc3428b0502ba4401c7431298120000093f96050000140290340000101088d05418c54060817e804bbe0c0⟩
def w29 : NamedWitness := ⟨.typeQ,3,[8,12,15],[3,3,3,3],16528,[176,108,34,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 14 378 0 0x8f6a00220b3e40801124ac2040089219819800c50a22040116846f02069341448101dda060b00f3810111201b40811d100a4040064811d0001ac40d26cf1a00033163c10001982011218ff000088ac2e8000cc954cc000664a9220003304022428800002214060427de000361534d0002c124968000cc100188301800088115840006628a2000025244bf0002c120331041d000128331700000c59867000220c4c4000220624dc00088ad5ae0008894c92000220a63b8001115309800049298160004492e32000224970b80022243f480011121f6e0004410f6600034487a5800112438f4000e9219f200068907e90003a2816c8001d140a8c00170a0360000c0597eb400f42cbf240011365f89004a1b1176801e8188b4800220c4592009435a9a30008a204741a96d001102d4a48016c101b20b656800d8503808980880008104e1897f6800e454bf6c00660838504bf240132096cda006904006816c9200581479ad0036021e88801c81037201e768019c50f36c006628578c0f3240038286588002d142dab00148a11bc801c2d06564003c081e72009ab40a3b001e0a0295800aa5014640119080654000f84022e001a4200dc8007c5005e8001f2801c2000c04007e001a631163c000cd88b0f00666c458600032622c2401c920224222c1801b120114004a644581809c25e603c0111a05831a94780089206941a946c00b9a04741a943c01112d4a06034895b21e004a8ad9078047340d2625f8f003324066825f8d80a8252fc3c0471297e1200a094bf03025a49e607802234b647801c9a06940b646c00b925b21e01a492d90301a448f30f00253402280f3078036343cc780581a1e636036c90f30f011c6879848028343cc0c096921bd92007890a21e001168160c02a9011bbc0022108ddb000e6846e18022341956c0019a0ca8600889051090008481e6f00bca40f30c0209a051120010d0144300826806cf0047440366c00b6201b060038900bd6001348051f0025240288c008a2010ec006b1006de004a880291002d440145801b520c1501ee803dcc001aa03f8080067802944002dc03a1a0007e00c6d00033008888001380c2340d264bf0120172402284bf00a01d265f8040019b2fc0180e4997e0080b0680450034992fc008018979801403a4b52814039340f480200c6a50240d24811d06a501403a6b52802080256c80a00b92028416c80901992036416c8050061a97e050178908c9897e04826894bf0141124a5f8060283402e625f8020c424f300500e9a03640b640a0019a5b2048200d2d90140c8696c802080247980a00b9a3cc028108d0f30280bc48798120db243cc05044921e60180a0d0f30041b6486f6060032432a060089219501004450ca80400668044c0a202400628160c0199011b848050508dc040286827cc03cc240224806c120364403601002e20144480509006c2406c4803602005a4014420088a006c480511060a80fa40006390841a001fc808ed000fc404768005b200bb4002d1005da000dc80acd0002640036800122001b418d800010213b340007d000da0003e0006d0001ec03968000f402534000790201a0002e813ed00016403988000aa040340004d005e20002281b6d00010405e680007e014440003d036da000168100d0000a4039880004a040440001d005da0000a81b6d00004405e680001e014440000d036da0144007264bf0000772402880160c88b0000b0481e8801108d4a0000d8101b20b640003049023a0069301c6400c044bf00005608160c2d90000f4480510004980be2001c20f300000e04072801e8c074901e6000148500e9816c800168908dc000f448042c019d00ca800044104e100a2000044500e98083200c4201e600025040884014400044140c8601ac800f88028800050100e2001e6000a09012a008e20028800198a00840021c00049200d800110902da00a3a000d80015ca02a40006c00159214f501f480160c4c488003181bdc10016801aa681c100014401ee68082c000fc00f4281b10000b40298680390021580e810001b002b0207240001200101a0bec02dc600012003b1401ca03ff008e180003c0e0c1017a000036036ad01b180b0200005400f820002400291015a0108300003c052120963000024021120000c011c9015a0119300000c05a92000050238d056a80b340000090621a0000381a4900001411c680ccc00000c06c48051000000412768095006a998ee20bd0209300⟩
def w30 : NamedWitness := ⟨.typeQ,3,[8,13,13],[3,3,3,3],552264,[3900,2412,744,2832,0,0,0,2196,0,0,0,0,0,0,0,0,0,0,0,0],unpack 18 230 0 0x2cd300020a0366620010501a41c0008280d2008004140648b8001350324260009a818fa60004d40c7c580026a068d580042f0b469a0004b0100c3092ae1800540195658005ac28691e0004216c9d60042f1364e98004b0100b1112d3bc005d01969d2005ac4871f2800422423da8017402d72828085850cb7e002e82865770007c1437b5c00ba121bd96001f0908de0434984c78200041405c290000600a02fa215330000720202a02149100009f0a9f78000ee894d3400063c499f20000c0146030001a11202e81056100007b0225f8000c789107400063c484a40000422424b4000210a0d80000108106a50000842c45ec000574622ed000f8631169000091188b24005948b53460054345a96d00162e297f680061f14bf2400600896cda002c5c43ced000c3e21e64800c0110a38c01034284390408f4c019080846f20046c14196b003fd0a01e1801ab9188b12000ae8c45878036dc622c180012231160600b2916a51e00a868b528780442c52fc3c01826297e0600c0112d90f0088588798780304c43cc0c0180221443c07df0908dde064784846e1803522419524042b12079bc05a90900d9e00d5c8b5281605d015a940a02e80a0a5041a940900030a017441a940601740ad4a02813f916a500c0090880e7106a500812842818f106a5004105c28073904bf02432042818f104bf014018c2a5f8060888140564825f80406ba14084c825f802145214b640b02e80a5b20501740502cd205b204825c8500ba205b20300ba092d901409fc896c8060048440738816c804094214084c816c8020c5a1405648079812173a140c54807980a00ea143cc0304440a0228403cc0203e70a0426403cc010a290a11b85809c0508dc2804e0481c98808dc2423dc2846e0c0270142370502430a11b8180718508dc080ab02846e020a16241950901740a0ca8100348906540405d04839e8803cc241290281e60a0334240f30104620a0288480f08901441401b4280a20203c214021c200ba220031c838511000fe802e888007f2016a44003f600ba22001f9015f91000fc402d488005b2044444002d2004e22001688111110006e800f88800372016a44001b6003e22000d90121910006c402d4880013204a04400091025022000408a871100017c02e888000ba016a440005a00ba220002b015f9100015402d4880008a0618440003e0138220001e8186110000bc00f8880005a016a440002a003e220001301219100009402d4880002a04a0440000d02502311600007ed101cc90d4a000155455b20000bfa882a61003529097e000267c50126105b20001a8851e60000bfa8827f10045f101e600022f850b64000aec2846e00028e241950001470a00f6201440002df0a0b06200f30005240a0510001ad05059a100288002868500a2000dec8801b0009c3442e86a12cb900018c0291c6800a200724441c9880005a0034e1400090095c22158750c520805238c0001e0c2e848000d80724440003c07b3220000604ae1108d320106830a8544000012a842140000702432210b03006fc400000a08fa140a04800000602e83405508041a0c02491000000812485112b194be923e38e2481080⟩
def w31 : NamedWitness := ⟨.typeQ,3,[8,13,14],[3,3,3,3],65144,[378,250,110,148,0,0,0,76,0,0,92,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 16 375 0 0x51e46000dd3a3bfc001ba7475b800374e8e930006e9cb096000b979609c00172f2bef8002e5e57bb0005c9b4620000b8f2c04000171f5a29c00373eb4508006e7d5467000dcfaa8c2001b9f256dc002e3e4ad88005c7c8177000b8f902e200171eedbb8002e3ce8770005c7badf700101338fee00202730c9c00135dea9b400f079ef36801e0fb07300004af5e94000135e8d34002c49d1a56004b53a348800b6a72acb000795e558d000ccbcaae40005178dd6800632f1b9b000c65e372d0019cbc6494003f978c89800712f190e801065e31f900248bc5a740031978b45800632f1686800ce5e282a001fcbc500c00389789ff400832f13ec801245d9a34000489b3456002213575d0003726aeb5800c04d5d62001ac9abab20023d329cd00012265395800884c6a74000d098d4c40035931a9640042a61a59800084c3447000109c4ed2800957ac202803c2f5840300785ea660a00f0bd4cc0c01e17a5cc20013274b98200dd4e9730300ca9d2e60401953690c10019265898200324e5fe38004cbcbfc68019570dee00013260a24500b41c0a28a00f0386b2800067388b15001eaf11618009e5e9c40a00f0bd3880c03917a7100803faf647c0001306c748000264d8db80004c9b0fa0000993611c0001326c1cc000142d7db00004c1af2f00009935ce40001326b818000260d6f580004c9a6a4000098b4d12000131699b8000260d32980004c1a41c0002083480200041065dd0000260cbac80004c1973e00005032e460000a05a790000262b4e480004c55ab4000098ab5320001314b490000262968480004c51df4000098a3bb200013168d73000942d1ab0002085a353c00250b46a300014168d340011e2d1a56002305a3488000b0b468c8014b1683140007e2cf1e8000fc59bb50001f8b325a0003f165596000122c644c0007058c808008e0b14030001c1627e2002382b3468000585575d000020aaeac8009514a7340002c28d4e80002851a9ac00600a352c8009f16c9d6000420d93aa800141b274c001c0364e92001c06c4c7800044d8989000081aea9e0001035d5240002065a77800f40cb4ec0019c1969d50025832d3a400c4065a73c01500d4027000dc9a804800129350084003726232a800f40c464f00040108f6a001b9a00dd000f2a00328367703002616cee05004c2cbfc6801e0d97f8cc0329b2ff1900653400f98b671a00781530234003e28f3c68025cd0f48d000f8a1981b00261433035004c280133014a3a00ca282947200fc5004c602946c0148500ca6015074004c502a0d803c0a0221000f0e40880a1bdbe00dd2402198144408150240155811bc0815024032a001b40811d240a8a000358800f36baa00002a4c82400002818f0400020829f780003e069e5c000be08025222620000880c4a90000c41893700046031196000a0043f4800076080082039600008c280082038f40008c285e80001ac10bb5000168b117f800033622f600118080aa30006091176800bd0622db0015c6c45a400498588b2400cd8a0164c6a64400488200bd06a524001a029808801341404e9897f68001604017a097e48017b14b691001d4296c920018c10f444009a021e76800b3143cc900354285b5600058d0a38c002a4a0cd0800411401f6001e18004984026d0000b080402000ad1002f4002f434e224004e0622c78006a8c4589001b4188b0f00a8831161201230622c18038a0c4581809101017a63528f000d494bf030052021e60600a40437b30006a485b248031410a21e002b1a038cc015f4046ef0001a1006e8006cf002ec900d9b0025220a65404c5802fe30006a80f420800a680067100147005e9a0007e000d469c40600a44d3880a01fc5a710040510a97e04806a343cc09009a286f602013090a20240101a03acc00a44046e12001c503cc240ad1a02ad000d82400f8a00d84809c240f22809a500018e440c5a003190000b40008a0078880010c01fc9061ea07f7400008106426805b40045180170488b000026820080c6a50000a1820295000c242d900002f810138800e53004190017c44bf0000d1025b200016304057a0014cc00a040f300001c8500bc8017d30036081e60001be0401f1816c8000f71400cd811b80007fa41950001322805d2014400019c280c120065880798000dd040a20002562809d30012880288001a70403cc000a88806c000147100d8801482002880019528004c001b00022c4810f400da10006c0008494006c00094481d8500d5e000318031334022200858c0014400de8a0198c000fc012e8202350000b40197da0560c0006c017702006900004800609a0179006bb600012009dc10596a058d400ac186a4c80001e100302044100001b00dc1a048d00370600007802ac10000900549a0000c006ac40e7200838c00003000b8200e54065e8032b300000932bc480000a010b10088800000200e8d05fb60c612275f0894840⟩
def w32 : NamedWitness := ⟨.typeQ,3,[8,13,15],[3,3,3,3],6106,[46,26,10,38,0,0,0,30,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 206 0 0x29070001c0d200800381922e00040324260008063e9800100c7c5800201a35cc0050b46ac001d168d3400100cab2c002850d23c0038a1a11800716c9d300040805225a77800a0805225a74800a0846f020bc98f0400010aa9980001154910000248c06000045158400008217a00002042ed40004084a40001c9092d0003920d800007241a94000e0c45da0098100a835346005016a5b40100a97f6801b152fc90024296cda008050f3b400d8a1e6480121622c4800c0c45878028188b030030204306a51e00642d4a1e00c04b643c018082b202377802c0832a48058900d9e00a2211d407a802e30006a80bc0b528140549038835281208c96a50180a9201886a50140b8ad4a018031402a004486a5008108ad4a0083f24121097e04830152fc0504a2a5f80606054bf008140a97e0085414b640a02a296c8120fc52d90180a925b20281d14b6403006296c8040dc92d90041f8a1e604854143cc0504a287980606050f3008140a1e600854142370a0124846e12070908dc18049211b8280d14237030134846e0404c508dc040b8a0ca8480e14195050084832a040285065404071207984824a40f305011281e60204a901442405920288280114051010164804384028500510802920cd407c8000c72114d000fe8081a001fc81b3402a0001fb006340720001f902534003f101b88005b20871000b4809a200168821c4001b9031880036406310006c40c620004c821c400091043884650422000040826340005d04e4805400005a04048000b0007102e80000ac08c900015409e200022810440003e007880007a04110000b40462000150054400026031880004a02310000540b6200007005440000d02d8c4580000c96a50000b9201905b20000c120590086425f80004c52d90000b8a3cc0001e240b200fc80f30000b8a16c8001214237000204832a0002050144028800050502e4029100f30001a08144000585024400a2000cc500a2001312006c0039144228171002e6000c6064810328000a20044502480005a018050248000360014506e80001201d4d0a4a0d5401698a4c80001e0fd0201d00001b0119205900000f0281205900000303912015006460000120ac9012800000e0685066601d20000050102807c00798064800000c020a0c8c04040000020545010806e326611e244⟩
def w33 : NamedWitness := ⟨.typeQ,3,[8,14,14],[3,3,3,3],43266,[294,198,78,96,0,0,0,0,0,0,60,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 15 406 0 0x277c2001d4f9cac8000f3e6da2001d4f9a248000f3e574600139795b6800184e566e0015d79580800184e4a9e000797901f8001e5ddb2c00078f3a0b0001e3eb450801d4fabd02000f3eaa30801d4fa9482000f3e5c2480139796ee200184e5b4c8015d396b8200184e4ad8800797902e2001e5ddb7700078f3a1dc001e3e8d73000317a3560001e4e8d46001457a34d000485c0245a8d220015d3a346400244e73f6000f179a758003c5e55c3000313956a0001e4e559f0003179565800485e558d000d979561000514e557b000fd301996955c8000c4e5569001a578c89800065e321d000c178b43400245e280600019789ff400305d9f320003d32b0c8000f4ec9d6000793b275200515ec9d3c00fd7b274c00485c0485ac9d1800cd3b274300244eb084800f17a9992003c5e5a77800317969d8001e5e5a75400317969d200485e5a73c00d97969cc00514e5a72400fd7015d6969c6001b4e5a70c01a578dc0f00245e31f48001978c7cf00305e2ce3c0055789f5200065e27d3c00c17012b000193ec748000249b1b70000926c238000249b0730000916bd28000249af2f0000916b818000249adeb00009168a88000245a28700009168578000245a143000091680680002499fff00009167b580002499ebb00009165dd00002419759000090658c00002419615000090648b8000241921300009063e980002418f8b0000905a79000024969c90000915a280000245688500009156ad00002455a99000092565c000024559550000914b4900002452d090000914af800002452bc5000091477d00002451dd9000091472c00002451c9500009168d4f00030da34f4003f368d2b000d8da34640045366ee600048d99318001236557200024d8dcd8005436372d00090d8c898001e362d1600150d8a018001e36c9d780030db2755000c36c9d2400d8db2743004536ab7480048da85520012365a7180024d8dc1200543631f480078d8c7c6000f362ce480150d8b38f000f3627d480078d89f46000f36232a80030d0b7ea000c35e66390012d0a38e4004b403c3906305798204004b4288810012d4fbc000480534d000120112fc000480441d000120d00424a7970000d84010a2619c0003618988000ba062548004081893700051062470002a0188e60011886232c0028856af20001e25ab5c0009c100188001844c920004e0530980020a14c0b0006324b8c8000c012e1700027047a58000905015c8015c40fd20000f043d980039650f4b000630439600009090e3d0003c2434500009050cf90003c242f40000a210b7f0000c065fb6001ec597e48000f3622ff000a2d00e4c88bd8000c0407b3222ed00084588b6c00393622d200180d88b2400c635a991000f0d6a5240060356ce3000fcd5b2b4002d35302300054d4c044006f352fed0019ed4bf6c001cb52fc9003f6d2da44003c34b64900180d1e6b4002d343d11001bcd0f3b40067b43cdb00072d0f32400fdb428e3000c6d00f0c00e51403b1002ec500c18004d1402eb00088500b64005c14026d00100502c8400804006c040156001345004a400ff0400e10008c5002f400d704007e000ac5a7112007b269c418003cd88b150028b40393222c480030101fec88b0f000f2622c2400e4d88b0600603622c0c01e6d6a51b003c35a940c004ed5b21e003f356c83c00a2d4bf1e0010b52fc6c01bcd4bf0f0063352fc240072d4bf0300b134b646c00f0d2d9030013b47983c00a2d0f31b006f343cc3c018cd0f309001cb43cc0c02c4d0b6490001b42887800c6d03d4800d9e0019040366c0294900be2002024028f80294900a3b0033040222c00a81006db01080401488020c90051600630400dec03a49003630022240072c03009001b6002a2411450006a80451100153006334005340054d001470081340033c018cd000b7003b34000fc0204d00033003b340009c02c0da7101800c269c4050102da71004015365f8060030997e014040b65f8010054d6a502414135a9405009cd5b2024019b52fc0906fcd4bf01401834b6405009cd0f301401834288090060d08dc2406f340f30901fed00d8240a8140288900785006c2408a1419e501da40666300063904e0506794076900002044193622c00033cd0054c01388013846a50000c90405a3009920099116c8000030101e0c024c8022844bf00019e0402730b640005041020ac01b0801b041e6000015040db30099203cc00057010126c012080b640004814018300242023700018c50060c00c040654000570406c2006c1014400017410060c027c80288403cc000ae04025b00b1200a20000e4501ecc014400129040802003cc001a8501f4800a2000ea1403d20021c00068500bc8006c00006141062000d8004185001b000fc0414450150402f2300063068f410014401c7340a030003f0045c1000d80013341be30002d004a41000d002a4c012c40006c028b0405330072100012002ac1003d007c8c00024025b04144501504031b30000781a1090001b01c73405330066200005406601000120039241be300003c04a4102fcc0030800009028b0405330072200001802ac10049007c4c00003025b0433c5026d4025b30000094878500001402934000010118d0440c984c84b54477a00⟩
def w34 : NamedWitness := ⟨.typeQ,3,[8,14,15],[3,3,3,3],15256,[126,86,34,64,0,0,0,24,0,0,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 14 296 0 0x28c020001df40f10000ef9df08000e7cdb4400073e4a9e00072f203f00038f76cb0001c79d058000e3ecb8780072765c2a00393b2c6e001c9d9632800e4ec74f80046f5e97c00237ad142001c7d5461000e3e5cff80072f2e7ea003939724e001cbcb922800e4e4ad880071f205c40039776ddc001c7b4ffe000e3ce87700071e5a7f80038f91a5e001cbc78ef000e5dd736000726721b000393b274c00509d93a480164e5a7480142f2d39e005978dc120028bc6e0780245e31f4801a2f18f9e00b178c7c60068bc63e180245e2ce4800a2f1671e0091789f520068bc4fa7802c5e27d1801a2f13e86009176684900149abaa600084d5d52400926aea860091329c49001498d4a600084c6a524009263528c006931a94300489d9dc0800c4ecee03006274b98300317a5cc14018bce780c0225e69a060112ecf902002132b08100109ad9b480082c79da4004160a4d30088b029e980445d388f800c5e9c47b0062e1bdbf003130dedf40189cbf0040215c00d4515100008968a1c00079342bc0003c9a1430001e4801a8a01a000112cfff8000f267b580007933d760003c996300001e0cb0a8000f0657e80006032bbe000301922e0001e0c9098000f063e980007831f160003c168a00001e4b4428000f2565c0000792b2aa0003c92be00001e495e28000f2472c0000792392a0003c9a3560001e0d1a68000806883600050b3f0b0002859570c00120cab50002906559f000b832acb000f019563400540c6e0900202631f4800413167240080989f5200104abaa3001a2439678006121c7dc0030988caa0004086606800c14330330060ab643e0050d1e61f00286803cc0511f803e4807cc0289f801e4806d02058253ef00001129a6800008912fc000044883a000022662e0000213313a0001099867000504c4c4000082625b40001920231224dc00090311960005816ad7000260970b80013043f4800058a01a20345000060a01a2033e400060b2fdb000fc588bd8008e0c45da009a0622d2004c0b11648034814c044005e2a5fda0033152fc900641a1e88800bc50f3b4006628799200c83432c4001c8a16d58003c500ec4008e280402005c04017a00028a005e800481015111162400c8100b991161e0184988b0900440c458300382622c0c03382d4a360100d6a50300364ad90f001d352fc6c02b12031312fc3c00f9297e12002414bf03012c496c8d804034b640c00d921e636015890f30f00a04879848009043cc0c04b1201b3c019c9006db002a0801b18000840072c01dc207850006a8033a20028e003cd0003f009368088897e01804428088897e0140162cbf00201e15a94050081a001312fc090110a5b2028040d00d82401c4838d407c200031c8364d057280c84054060001021262400a644580008b240044001446a500011408028c0229004b116c80001102044300d2400e044bf0001400809cc002905b20001941011983cc0002649027980a4203cc00049020033009c405b20002014237000208a0ca800104102d100a2000074502b9004f100f300020820510001dc901b98035200510003d8201b1003cc000782073200288002c0a0202001b000138a0942000d8003f0a0036000c09095a80d84007e6000c602bd14014803c4c0014400d628007e0024b420c60005a008e040c860003600a114001200780a05840206600012015c04132a01cd00001e02686823cc0001b021e480fcc02a900002a01601075980001e036c103d18022200002407702047300001801912018402236018080000301de080554055a00cc30d0c40000128cb140000500d5a0000080b4d07118968207bc245040⟩
def w35 : NamedWitness := ⟨.typeQ,3,[8,15,15],[3,3,3,3],33126,[338,196,71,330,0,0,0,213,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 15 175 0 0x248b8001d41921300075063e98001d418f8b00075063550000da18d3900036862b30000da18ab100036868d34000221008e49565800238632380006e18a060001b84348f000fa50d08c00009427cc000fa5076b0003e96c9d3000221008e8969d200238631f60006e189f58001b8439654009090e3e50062242817000909077dc0024262620000da5896d00036942f40000fc10bb50003f0403ea0252000090500028092d000621403ea01b000009050188806a5000009622f60029e588bb4024015a96d008ce54bfb40239952fc90039452d9b40233943ced008e650f32400e50622c3c003294bf0f0006252fc0c059a90f30f0006243cc0c059a1079a86a50241e695a940601dc56a501407f15a9402054056a5004158242e9a12fc09029254bf0140bda52fc03016e54bf0080e5a52fc0107e252d902415824b640601dc52d901407f24b6402054052d9004158143cc0907e290f30140bda43cc03016e50f30080e5a43cc0107e25040c808dc241031423702010c508dc0404724195090086506540801da41950100869004c803cc24244940f301001a9014424006a405101001a900871803a94021c2020650051180c41401442039e5001b0801714175d01cf400063907ecd000fe40d4b4003f60446d000fc825514003f10352d000b640d4b4002d2018ad000b440d4b4001b201b4d00026402bb40009100aed05d74073d00002041fb340005a00f49031140001580bca40004501c8d0000f4072340002601b4d000054173340000d05ccd88b0000449402991a9400037e1040c85b200005b942f5a12fc00030852d90001091479800057a5066c80f300021c942d90002f0508dc00075141950001d4501a2805100008e140eb200eb100f300024810288000f69409fa0051000722500a2001e22401b0002949003600287243b7d02a4400a930006302f1e100144027c14002d0134c50006c01fb94406b0000900f3c50e3940a91002a4c0001e0bc7840006c09f090000f04d3240002407ee90ad6c00003052024195d01bf40000090632d00970039e800001c013141b03008e200000500ae504bac00b8800000c02e1418cb000001051e50e94c84d08842a408340⟩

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

theorem leaf_shape : (leafWitnesses.all fun q => decide (q.kind = .typeQ) && (q.special == 3) &&
    (q.floors == [3, 3, 3, 3])) = true := by decide +kernel

theorem leaf_names : leafWitnesses.map (fun q => q.names) =
    [[8,8,8],[8,8,9],[8,8,10],[8,8,11],[8,8,12],[8,8,13],[8,8,14],[8,8,15],[8,9,9],[8,9,10],[8,9,11],[8,9,12],[8,9,13],[8,9,14],[8,9,15],[8,10,10],[8,10,11],[8,10,12],[8,10,13],[8,10,14],[8,10,15],[8,11,11],[8,11,12],[8,11,13],[8,11,14],[8,11,15],[8,12,12],[8,12,13],[8,12,14],[8,12,15],[8,13,13],[8,13,14],[8,13,15],[8,14,14],[8,14,15],[8,15,15]] := by rfl

set_option synthInstance.maxSize 100000 in
theorem leaf_cover : ∀ a < 16, Nat.testBit a 3 = true → ∀ b < 16, Nat.testBit b 3 = true → ∀ c < 16, Nat.testBit c 3 = true → a ≤ b → b ≤ c → a = 8 → 
    [a, b, c] ∈ ([[8,8,8],[8,8,9],[8,8,10],[8,8,11],[8,8,12],[8,8,13],[8,8,14],[8,8,15],[8,9,9],[8,9,10],[8,9,11],[8,9,12],[8,9,13],[8,9,14],[8,9,15],[8,10,10],[8,10,11],[8,10,12],[8,10,13],[8,10,14],[8,10,15],[8,11,11],[8,11,12],[8,11,13],[8,11,14],[8,11,15],[8,12,12],[8,12,13],[8,12,14],[8,12,15],[8,13,13],[8,13,14],[8,13,15],[8,14,14],[8,14,15],[8,15,15]] : List (List ℕ)) := by decide +kernel

theorem leaf_edges : ∀ x y : Fin 5, (y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)) =
    (Kernel.edgesOf .typeQ).contains (x.1, y.1) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem leaf_main : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
  unfold OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H4_R1.H1
  intro b e5 cs hcs hmono hsh cE okP
  let cN : ℕ → ℕ := fun a => cs ↑a
  have hcN : ∀ a : Fin 3, cN a.1 = cs a := fun a => congrArg cs (Fin.ext (Nat.mod_eq_of_lt a.2))
  have hmem := leaf_cover (cs 0) (hcs 0).1 (hcs 0).2 (cs 1) (hcs 1).1 (hcs 1).2 (cs 2) (hcs 2).1 (hcs 2).2 (hmono (by decide : (0 : Fin 3) ≤ 1)) (hmono (by decide : (1 : Fin 3) ≤ 2)) hsh
  rw [← leaf_names, List.mem_map] at hmem
  obtain ⟨q, hq, hnm⟩ := hmem
  have hsh' := List.all_eq_true.1 leaf_shape q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsh'
  obtain ⟨⟨hK, hS⟩, hF⟩ := hsh'
  have C : Ctx 3 3 q cN := by
    refine ⟨by decide, by decide, by rw [hnm]; rfl, hS, ?_, fun a _ => (hcs (Fin.ofNat 3 a)).1⟩
    rw [hnm]
    intro a ha
    interval_cases a <;> rfl
  have he : ∀ x y : Fin 5, e5 x y = (Kernel.edgesOf q.kind).contains (x.1, y.1) := by
    rw [hK]; exact leaf_edges
  have hfl : ∀ r < 4, q.floors[r]?.getD 0 = (fun r : ℕ => 3) r := by rw [hF]; decide
  have hok (j : Fin 7) (r : Fin 5) : okN 3 3 cN j.1 r.1 ↔ okP j r := by
    unfold okP okN cN b
    split_ifs <;> simp
  refine ⟨wF 3 3 q cN, ?_, ?_, ?_⟩
  · intro x y h
    have h : (Kernel.edgesOf q.kind).contains (x.1, y.1) = false := by rw [← he]; simpa using h
    unfold wF; rw [if_pos y.2, h]; rfl
  · intro r j h
    unfold wF
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    rw [if_neg (fun a => h ((hok j r).1 a))]
  · intro X hsupp h0 T0 T2
    have hX : ∀ u, X u ≠ 0 → Val 3 u := fun u hu => val_of (fun h => hu (hsupp u h)) (by decide) (by decide)
    have hd : ∀ (u : Fin 7 → Fin 20) (j : Fin 7), dd (k := 3) 3 cN (fun r : ℕ => 3) u j =
        if j.1 < 3 then 1 else 3 -
          #{a | b (cs a) (j.1 - 3)} - #{m : Fin 7 | 3 ≤ m.1 ∧ u m ≠ 0} := by
      intro u j; unfold dd; simp only [hcN]; rfl
    have T0' : ∀ (u : Fin 7 → Fin 20) (j : Fin 7), j.1 ≠ 3 + 3 → u j = 0 → #{i | u i ≠ 0} < 4 →
        0 < dd (k := 3) 3 cN (fun r : ℕ => 3) u j → dd (k := 3) 3 cN (fun r : ℕ => 3) u j * X u ≤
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

theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H4_R1.H1 := OMA.NB.leaf_main
