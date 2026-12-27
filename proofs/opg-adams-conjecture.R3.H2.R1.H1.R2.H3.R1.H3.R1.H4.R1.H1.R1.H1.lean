import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! # Named LP leaf Q3_0.1: 36 checked witnesses. -/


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

def w0 : NamedWitness := ⟨.typeQ,0,[1,1,1],[3,3,3,3],7070130,[46602,59502,18990,21522,0,0,0,2070,0,0,2532,2532,2532,0,0,0],unpack 22 394 0 0xb1d200038224d8620001c1116c238001c111360e6000e0885ae3c00038222d703000382226b7ac001c1113454400070445a19400038222d0af000382216850c001c110b3e18000704459ed600070440cf5d8003822164dc8000e088324c800070449922e00070440c9098003822063f70000e08831f4c000e08818f8b00070440d1ab0001dac368d3400020e9b2ad400076b0d98e50003b588c4e80001dac46271c00020ea364eb00076b0db274c00083a6cb4ec001dac365a7300020e9b500900076b1189da8003b588d9dc1001dac36cee040020e9b4b9840076b0da81e2003b588cc849001dac46642440020ea2025fe32c4c00025d2935fd80017418501b2f500135792baa0000d21835ac800174185ac200000de64d4cc00006f33404bfc651000004ba51682f0002e831201a432005ee624fbc0001a430678d0002e830b39e00001bcc59a680000de628097f8c92d0000974a0c8c60005d0614026af2482400050a1863c10002e83131b800001bcc18b380000de60bc1e000292205dbe000149112eb68000a48896f6000129154b70e0007f96a5b360000b8f8ad72800198fc563fc0002e3e0b0ba000171f157bb00005afd2a99800140c495244000a0620a880000cd9c841a2f2427de0005b669539e00028188a0f6211134d0000eb38276f800109e653a3800084f369c7a000427994ca8000183b4a62b8001fe5a9301800060ed0976a0007f96849cf0000b8f8a49680005c7c1180c000a06248ac200050312451000028188a25f80044e20511b8000a0620883a0011388069fa0000360134f9a0009438198b80000d802cc4e800250e2626200003600312da000943856af20002e3e4adc600033f6453320000ef4029924000d41c14c5c000d02c4a613000593724b9a00009e8823e700004ba9100fc9d03e3a000469211ecc000374448f5880040172479ec00200ba2009ed204020002c82021fa40006f9c90f9c000d7520871e8000f97a433e40007cbea176a0003e5f5092d00009d5a835280004ead410e000131f6a083a000174750402000c144281f38003774040ec40013ee42072c0009f721037b0004fb92804ba940040448068a00037bc102a30006345080d80002eb35406540002e8d202f4000ddd01015f0006ee80cbf900009e4365fb6000d21a32fd68004a2f100d21a12fd20008544d97e6c005ff788148c9097e480032136cbf120035d4c623080004f21b117b000690cd88bb40025178807981088b90003a686c45b6002ffbc40a4648445a4001909b622c9001aea62f331802240510560720d4d1802a42cd5b38c0163bc884680704c08c00bec26a5f92001e57443d23000f2ba21e64800795d10a38c006c2168513600220cd4086a6a047a6006b8fb4238b0005816a0f3d80088335065ac001605a82946003b9454145b000b852a0b9be500f93001afe9a079c800160ed028ec002e14a80ae6000583d405190002c1da0a24b5003c3000dc46207d345002eb001bd1620109802892d502ed068009d800eeb71a71180013c86801baf0a71120084966d388780128bc403cc0853886001d34369c424017fddb4e20c0148c91a7103003bbe8c458c0009e43400dd784458900424b3622c3c00945e201e604222c3000e9a1b1161200bfeed88b0600a4648c4581801ddf341120283cc0f007d34341581c83528f01263f3423b9582d90f00403b340f747825f8f017af3352fc0c00330e21e63c001986d0f303000cc368510f0051993428824011066a0435350237780438c1a11b92002c0ad07989004419a832a4800b02d41447802b8e6a0a212005c29502a5ea8079bc02da1ad03cc3000b07a8144480170a5405178002c1da0288600160ed00d9e004a2ea8051f001c1a4401b78004c76a006fc0002471a71020013c86d3880c0424b369c405007742201a43429c404010a89b4e201805707102919214e2010108a8da71004060a58cbf010009e4365f806021259b2fc02803ba1100f30212fc020074d0d97e00c02b8388148c9097e008084546cbf00203052c41120283cc01207dc5b41657b83528121149ab42651d82d90120251d342f1d2825f81207a9bb52fc0100c6aa21e604806354d0f3004031aa8851012051993428803011066a03ca3d02370904ca71a11b81802c0b507980c04419a832a0600b02d404254a028812035f2b41440300b852a01ecad00f3090763c9a0798080160f502880c02e14a80a21200583b405101002c1da01b048092175008d268014448027911006c2401482a8036a90798000067ec6814910c03e959007d2b11a94000330f02016f53000f1840195cc45b20000af38081c0b0c044881008910112fc00040e48279800010680d0330a98079c2200f384216c8000454e0408c3a400502841e6000130bc082d4d4c036211003c57103cc000309f020648c300ef0a206f60007785040c918601de1480ca8000ef0a0819230c03bc29016c8001de1450379c980163e2002c7c2046e0002d4b0407b2d600ea00806540010518082880007d6bd4032afa025242c046741008ce8100f3000467402088dd200a200038fd0a0bd7230105184020a304014400105180802719003d0c080252000ed401004e32007a18200438001da802009c640076a0400798007a18140bc52a00510002a1544134c44004380003a204082eca0081b50006c00005100802880053d60413c80a001b000520fc40fac8401f5904001b000e6be08a652540e509a0003180906a8d001680097d66800a2004beb34003f0006c02a0016800f66cd0006c00310868001200489f3400084025f59a393b1504024880000f011031340006c025f59a0002a00360150000f007b36680004801884340000c0244f9a00005812facd000028097d668e53514100922000004843c38d00001c01b00a80000a03d9b340000300c422a0000081227cd0393c1931043226208624c410c0⟩
def w1 : NamedWitness := ⟨.typeQ,0,[1,1,3],[3,3,3,3],23697024,[116280,105696,35232,35232,11832,0,0,312,0,0,8808,8808,0,0,0,0,0],unpack 24 345 0 0x5862000113405b0a900022680b611c000456c16c1cc0008ad80d71e000113401ae210002268035c0c000456c06b7ac0008ad84d151000047405a28700008e80b432800011d01685e400023a02d0af00030c905a14300061920b403400011d0067ffc00023a00cf860000474099ef100008e8033dac000c324167aec00186482c9b9000047401935700008e80324c800011d006492400023a00c91700030c901921300061920321d400011d006433c00023a00c7ee0000474058fc100008e8031f4c000c324063e2c00186480d1ab0004bea05956a00097d40200fb7047488c002b020331ca00044d046274000089a08d93ac002ad809b274c00781b132d3b001020c265a748022680499f2f00081489a804200089a235007800113446a00d80044d08c4ed40011341188ca400089a22f335400377a456cea800b3c48851d5003f8b9508f6a00db4c2a0a554002a9e56cee08017a784d9dc080491d09a5cc2008106134b98301134024cf9090096844d40f0c0044d11a81e100089a23503c100226846642480089a08cbfc700044d117998e4053dc22d4d1c80e910456ce390194408851c720237c1508f4e40c4252a0a51c800c005401c2c0962600004a3406baa00002d300811df0200067e09440000041dc0682f000171180809d86227de0000c69c2cf1a0002e2309023be040041dc124b4000019f80c8c60002e23059048000806a131e08000b88c25dbe0000ad400bada00015a8056f600002ce40a03d96846e1c0001dac02d9b000044d025ae500019ce00af7600001b48554cc0005b0e02a488000b61c05440000196284a7de0009c5b894e780005b0e0a9a680020e2c04edf00003e1c29d1c0002e788938f40005cf1126540000a81204c57000263640980c0002a04812ed400098d9023018000b61c0456100016c3808a200002d870912fc0010716022370000b61c0441d00041c582adc600006f0114c2600014880a19f20002064042ed400040c8282010001acd1502a30000264020360000042c065fc8000ce402cbf48000f391188c200033900311720003ce4440501020d4d1800ce70356ce3001af348811d3e400a8ac1898118000f90052fc90011340887992002268110caec002b6e2a195480012ba542dab000adb8a85b320004ae9503ac2ca051c60028d00502da2ca006738301267e0811e98024cfc04238b000b394a832d6002197150528c016a492a09db494026c886011954100f93002ad20081f1400079e1503e04000f3c2a07a58004d04540f39000bfd0a80a560013cf9501464002ff42a0339c1400f0c00339c22019ba9400bac00339c220339c140084c00110d22019a714004ec00113422021ab1088b210011341b116300039844622c480136ec8c458780145f9100c7448445860023460988b090012b0631160c0097e04622c0c00ce7088070fe4009ad418d4a3c0134dc256c8780133f8881b35a412fc7801f1b868510f00614b950a209000fe12a0628b1400cfa86046ef004d6a0908dc300009c2a0f312001fc2541950c000270a8288f00767e95051090002852a09c121403cde0081a21a0511200050a5409ad42801b3c009ad4440786c280147c00cdd444077d02800dbc00aca444056f8a8006fc00dfa44422dd628003540441884404356212fc05802268365f8080073088cbf00e011509197e01802325232fc020097e0465f80300de6f8cbf004030f91197e00401dcde200f5b90026b506352812089a0095b2024022682297e0481de4a4428809030a5ca851006007f095037b78a0067d43023709022c904846e020004e1507980c00fe12a0ca8080013854144090307eca828806001429504e090a01e612040d10d02880c002852a04d6a1400d82404d6a2203c361400a224066ea2204d6a14006c240334e2203c361400362404e5ea214f0a140018e4202262201afd10798000005f41a002fa0c01efc04010e6011a94000331c80802724300706210b640000aa581401b5a1806d8908032fa0225f80003d35010118384003e2810f30000033180803a20300b8aa1002d7d442d90000a4d1820568e081e600002c040200f054c04a8e04012018103cc000191be0804efc300ca2c10195000172bc040277e1806516080b64000b95e0a016da0c0386904046e00011f00106540013338120053e14026300402880002b020500c684a00732030129c01004d1c0403cc0009a380207cbc0802880000a440a03ba60c043a28401752c100510002ea580809480027721500dec0800870001b810100dec0800798001b8105010f98a006c0000010910195a8a005100033bd1100bf28800438000e0d0101bb58a00360001dd31100510001b6f2a05e711401cd5880006421000d80000c840809e2b50006c002a9b40855c685047c6e2009ad40c380a782000c6077bbf010082c88000b40052050d0082c88000a20052050d00b24880005a0033c30d0006c00383e2a000900051085404bf0280011d100002400aca41a0f9f6140c492080000f01593c0d0001b005b2f1a0002a000af2340003c01175468000480061315000030052951a0000500b65e341f3ec2818924100000242b2781a00003800af234000050117546800006006131500ae72a000002008952d04786866a2d2c213c9c8089e4e400⟩
def w2 : NamedWitness := ⟨.typeQ,0,[1,1,5],[3,3,3,3],27992424,[155532,169044,59136,59136,4476,0,0,5184,7932,0,8364,8364,0,0,0,0,0],unpack 24 391 0 0x1647c00078de16c88c000f1bc0d8e90001f0f89b1b700030e413611c0006be826c1cc000d7d04d7db0001e3785af9b0003c6f035e9400061c826bcbc000c3904d7030001afa09adeb00035f41342bc000eafc16850c001d5f82cf6b0003abf059ebb000757e0b245c000eafc06484c001d5f80c7d30003abf018f8b000757e0346ac00073803655a8000e7006ae08600117421b27580020f59b2d3b00083d636a01200091c84d401e000bc70989da800196e13119480061e635e66a800f78c6b53550059f8ed00f2a007b9dab677040041eb36973080107ac6d40f100204009a81e1002cf293321240032dc265fe3800427e6bccc7201ef18d6a68e40a7b31a01e1c80f73b5402eb90135e4a80427200a9d550034ec6000522200146b89626000028d70400d3b095d5000056d00408ffd09440000041580682f0002121c28046502004182093ef000097fe0678d0002121c2804158124b400023ff40c8c6000424389008ca040097fe12412000106080c78200042438176f8000082b12eb68000105625bd800029ce82b70e000347a056cd80000d1d12d728000d1e8255330001b2882a922000365105510000106bf1a9f78002db1c1539e0001b2880a69a000b6c7013a38000082b0a71e8000105614ca800003474498ae000347a0930180000d1d125da8000d1e8246030001b28808ac200036510114400006ca20a25f8002db1c2446e0001b2880883a000b6c701003174253f4000040bc1a7cd0000ce84331700005913240086891313a0003929862620000b2264c4b6800127ea96af2000032b4ab6ac000333c24019f090999000107ac053248002b3502a62e00054e1014c26000fd20129816000609604b9a00013326297190000189091f890005ac7ca3e700006acb247b9c000b75b48f5880033cb691e7b0005e21c220100017e4d243f48001d5bc487ce00044e0810f660005e24521e9600060960438f4000117ca867c8000645010bb50000c8a0a000a214092d000082b0a004158408c1000082b020d4a00012de140009c2800415840438000082b02080400067f5565fc8003c5402806e19325fb600285482cbf5a0005d48d97e9000b9869b2fc90010887365f890000c666806cdbb2230800211d2080013db222f600438b60c45da0005d48d88b9000b9869b116900108873622c90000c666bccc60013f98d0201ae835346007e89ad6a5240004039ab67180022e01530230046aa66a5fb6004b654d4bf4800057f1a97e48019f1d34b649000100e6879b6004b654d0f3480000679a1e648019f1d3428e30029f88a85136000e9c55015012a047a6001b528d079ec001d38aa0a51801409454145b0005682a81f260068f1d503ce40012c02a051d8002b415405190004b00a81f0115003c3000a9d428007535000a450801830009e4c0409411e80175800fab304022e0003a5ea80426007c7055006e40016202a00ab0006ba4540906868009d801e3b90400e10009576a800fc00085b95001d400255dab4e23000107d369c448015f066d3886001bcfcd0043e56538830068ee2988b210001459b1163c00187b3622c6001029c4c458a80207fcd88b120073ec1b1161e00389a3403e34191161800d9562622c240165a26814b7a4006402191160c001019a400bd0211160600c8043401c0ca0077958c6a51e00d9f99209184905b21e0000b41297e3c02ffeb352fc24000d6e6a5f818022b90d0f31e0045721a1e6120006b7343cc0c0115c8681d22f502887801de566851048010a7150436eca046ef0077958d0798900214e2a07ed0940511e0065761a0a212001aeb540fee828079bc02cf76340a2240035d6a806cf0077959500d83001872aa056d61400a3e00a00e1201446002e1854021cc003e82a8036f006492d502b6b0a001bf001a13090e0ed4a000d5013f500da710200083e9b4e2030060c9369c40400de7e680d782329c402013bab4cbf016000a2cd97e02400c3d9b2fc040040a7365f80700bb636cbf00c026478d97e014025759a029cc4c97e010041e2132fc0180c57c3409610a0021d74c97e00808afe532fc0080c8043401c0ca0077958c6a50240c17c120616f905b2024012241297e0483123c352fc050024a26a5f806006588d4bf00403f8a1a1e604807f14343cc050024a26879806006588d0f300403f8a1a0748bd40a2024077959a1440180547e5410dbb2811b8481de5634237030023c4a83cc060151f9506540c008f12a0aee5940510240054c1a0a201802ccd54107d9280798482cf76340a20300599aa806c12077959500d804008d22a056d61400a224093319201440800ed75401b09032496a815b585000d3b20006c4804dd624383b5280031c85522a35e6000018dce680b7ceb00110410093f0046a5000103928202a078c02450422d9000021438103f7446001476200c88b0897e0001b5b80401f231879800011142240b4931800bf40802c118216c800061788100b765600ed95907980002a5a30823e62300bb59081e600015f12040acff9802fe5040dec0008c0a0205ea64c0ca8000db900205ea64c0b64000db900a11b8001a2b3340c067980ca800043c80409a1d280a2000021e4340fdbf1804ed208033a98201e600070440101d70020144000702f0103b3346012dc8200ebe9080288001d7d2040881410021c001659004088141001e6001659014058c52800cccd0007f74200510000980410341a82004380016cb81006c00041612a00a20010584040c05be80118450003600095f51203cd00803beac2000d8006835010d4faca0365ee404d9af1800318268b7814005a00554006800a200aa800d000fc00b7001a001680209ca34001b006a9bc6800240005179507c6b46000120009fa81000210027371a133ea9413aa2480000f0186630d0001b00751c1a003cc1400015002a2d120001e00c1a634000240091f86800018037d50d00002c027371a0000500ea3834267d52827544900c331860000129e28d89004da0a00000e0035e89000014060d31a000018048fc340000101bea86d86f50218dbba096506a80⟩
def w3 : NamedWitness := ⟨.typeQ,0,[1,1,7],[3,3,3,3],4989254,[35868,28076,8596,8596,3896,0,0,392,0,0,0,0,0,0,0,0,0,0],unpack 22 406 0 0xb1d200001884d8db80000c426c31000006213615200003109b08e00003104d839800018826bd28000062135e5e00003109ae3c00001884d71080000c426b8180000c4135bd600006209a2a20001fd02d1438000fe81686500007f40b42f20003fa050093810013741285780010ca020127020026e8250a180021940680680007f40b3ffe0003fa059f0c0001fd02cf788000fe814024e04004dd049ed60004328080979049ebb00043280c9b90000fe8064d5c0007f41324c80003fa0192490001fd048049c08010ca09245c0004dd0100938100219412484c0009ba0321d40003fa0190cf0001fd00c7ee0000fe8063f040007f402012702004328247d3000137404024e0400865048f8b00026e80ba890000f2425d3dc00079212e5140003c909726f0001e484b26a0000f242592e400079212c4980003c90962310001e484aab70001e4825554c000f2412a5cc0007920952cb0003c9049c290000f2424e0dc000792026b940003c90135af0001e482940a0000f24049fe40007920a4b180003c90525710001e4848c570001e4804624c000f24122c4c00079209160b0003c900d1ab00030080655a80018040364e98001e709969d8004f3c4cb4e9002f3a26a01200079c1313b5000432891f1ee001b944c465200079c45e66a800351220349a41a9aa8011e81a147540074b95052aa0028cea807950023d054021a800401ab67702001e709a5cc2004f3c4d2e60c02f3a26a07880079c133212400432891f1d24014d04cbfc700079c44069348353472023d03428e39011e82a0a51c806c25500f0e4047a0a8042720080354081cc451000000e381682f000178e02040e6227de000071c0b3c68000bc709020731125a000038e01918c0005e382810398890480001c700c7820002f1c25dbe0000d3f02eb6800069f890280a08dec00007638102cd210dc3800033d816cd800048cc2b5ca0004a72158ff00006c902c2e8000364815eec00022a8480e2b8854cc00026982a9220004bfa0401b242288000087a4053ef0006282129cf00012fe894d3400151b829dbe000109a24e8e0001b531271e8000da989366c0001370099f200009b824ca800020470262b80019a6813018000811c2976a000669a049cf00006c902496800036481180c00097f408ac20004bfa0451000025fd0225f8002a370111b800097f42883a000a8dc2662e00008d613313a00007841898800023584c4b680001e115317000077012984c00073249014d2103f12000025451f380002f4448f8e80007d7247ac4000a3712015b1104020000f4a021f38000432890cf9000003ca85da800001e5424b40000712a0d4a0000389504020004c40acbf900090d1165fb6002fa20b11840024344188bd800be880bccc6001a88440861260053a046a68c00631c08106450001b0889811800280c14bf6c00936e0a5fa4003fda452fc9004499021e6d800c55c50f324011264286576001191d432a90003b0ea16d5800413950b664000c3ca851c60030e654289b0002ab2a11e9801aab1508e2c004540a846f2000005541e7b0002ab2a0cb58008a8150656400000aa81f26005560540f4b000ea52a079c800c94d5014ac003a94a80a3200325354044a0005e12a01ef0000431500f0c008612a805d600080854022e00052daa01098002dbd50082800156ca803720002fb5401560003c92a020024222c84008651b11630003ce0d88b12001e704c45860030cc2622c2400865131160c0124c91023d018d4a3c03058095b21e004328480ae5d04bf1e01dc664813d4140a21e001a0c68510480061f540d764a00c358c08dde003d904846e4800126542370c00175ea0f31200187d50654900024ca832a18002ebd41447802e582a0a2120013e5505a71a8079bc0034f0d03cc3001391a814448004f95405178004e46a028860027235023d02801b3c005b29100d83000600a80db59400a3e0064bc48036f0047a05400df8022502a18204500e3ec8000d5007f3a340400484bf016010ca365f8080079c1b2fc03003ce1197e010063384cbf006010ca365f8020199712047a031a9409055ae12b64048086509015cba097e0483b8cc90ca804002e0a812ffd40a20240279468510060061f540de06a00de68c08dc24023084846e06001265423701003adea0f30180187d506540c0024ca832a020075bd41440902e60aa0a2018013e5505a71a807984803578d03cc0401c71a814406004f954051090071c6a028808038e3500d82800600a811e81400d8240200c8806c02003005406daca004019000a2240372848036120443e5400d890209f2a17b62500fe748000c7207f3a3401f9663cc000031c12407888401b06846a50000ac2c0ad9000073ea2402ca06018f88802da80897e00016d4010205e1079800000340101023980278d200b6a0216c80005b50040b244400619841e6000004c4080ec30c0412710039bc103cc0001cde020217830117c6406540002c89040558460239a880b640004170280a820c08dc000fe0c481c2f08065400070a408124f1400005180a200000218900e1428032683016d804010918403cc000848c08144000930824073b86034c3880240e88028800143f4100093a8004982004380021f9020012750009304007980043f21403600004032a03e3c50028800129a220149e20021c00131a0a03c525001b00003ba2200a200064f890375aa802d944000d800035d120198050077de2000d8003bef04329eaa031c390075aa18003181f01f8100143a0002d0031e28d0590f180028800bf985000fc006f3c68005a00a1a034030c0a02c878c0006c007dd0080024003fda54188906026f704000240137b8083e0d940b4a420113ac30000783dcee1200e03400006c014d81a00478300005400a06120001e00bec0d00009002d026800018037b33401006800001402fb0341f06ca05a5a90000024219d068011e0c00001c02818480000a02fb0340000300b409a0000080deccd0336d19124bd21e5a0021d97800⟩
def w4 : NamedWitness := ⟨.typeQ,0,[1,1,9],[3,3,3,3],393012,[2076,2544,816,912,0,0,0,96,0,0,96,96,0,0,0,0,0],unpack 18 448 0 0xb08e0004f80d83980027c16b8180013e035bd60009f01a6a40003302d34480016e1699b800003034ca60000185a3290002dc2d0f28000060685780016e0b4286000b705a0a10002dc2cfae800006067b580016e0b3d76000b70597740003300cbac80016e065cf800003032e46000018193f90002dc0c95a8000061648b80016e032426000b70191710002dc4c816800006063e980016e031f16000b701759900027c4b98880013e25a7900009f12d3920004f8138d900027c49b2880013e04b4900009f125a120004f81a3560002406cab5000120366394000902313a0000481100fc0810db8007e01b27580030c6cb4ec000e436a0120005a2313b50000c110b7e4000906851d5001653423da801a95a0a55400128d010d4004608807950040b4402f28011422010d4003611b3b820030c6d2e61000e436a0788005a2332124000c1108552401b9486607000683428e3900b29a11e9c80be8d0528e40094680937002104403c390205a20175c8036110084e401b0880c24800750962600003a81afec0006cc28087c4aea800049e0d6b200036604005460123c4a2000001680d05e000426267de00027f0a01862278d0001500b39e000012019a680000900800a8c005a0925a000123c101ef092318000120100a210037e1241200001e020186223c10001500b1b8000012058b380000906bb7c0001c835d6d0000e40adec00004f856e1c00093c2b66c00013e15ae500024f0ac7f80006601617400027c28092a8003908a99800049e152440007c80a8800003e434174c427de0000961539e0001f20a9a680030f013a38000390680108c00601071e8000318132a000027c498ae00049e04c0600009f0a5da80012789273c00027c280228c24b400016828c060003e4145610001f2022880000f90512fc001878488dc0003e42441d00061e0b4f9a00024c598b80000c02cc4e8000f3062620000300312da0003cc94cc80004082a6490002af053170001ba82984c000d5c12e68000174097190001652400b4208040003c0043f4800262821f380012cc10f6600025e2871e8000bea433e40007742176a0003ba9092d0001dd4842a800240241a94000775208dc000138104380001dd4820e8000eea410080022e0a07ce000f78103b100001b281cb0002ef840dec00177ca00602001e0201a28000f0040c3c00177d20546000bbe501b00006c0480ca8000ee9405e8001ef0202be000f78197f20000c06cbf6c0014d34028884bf4800141365f9b000c6232fc9000ea1197e24003488c4610000603622f6000a69a012f4222e4000ab1b116d800631188b48007508c4592001a434071783ccc60042c34091b8353460085834096f82d9c60042c34159c8260460024ab52fc9000cc1a1e64800660d0caec0038a685b56001c53428e3002641a00c65023d3004d41a11e50002a0d08f04001c8684716000cc342379000df9a0cd50002a0d06684001c86832d6000cc341959000df9a0a518021f0d0516c007f8681f2600c3f340f5d0018c1a07a5801320d03ce400d0e681476003fc34053d0018c1a0295801320d0146400d0e680061001e00801e1800f00100dc8003278806d2001184403060024e620175800721100a440000888045c0036bc402130014a2200dc8000111005580086f88027600199c4007e000c7e34e22400174da710c003ea6d388480147469c4180183234e2060069110006211163000150d88b12001aa8c45878009c440468844586000393622c2400f79b1160c00e59188b03004c8881a8307981e00a8068203b06a51e018f06820e305b21e00a8068369104bf1e011436a5f8180198443cc7800cc1a1e60600660d0a21e0057068510480180240c606046ef00321241e62400c0120a23c00bd0d0510900120a801f9403cde0138068144480090240330a006cf000c0440360c00761200c040028f80150120144600059100cc2800dbc002d110bfa200035406048d0019e0007c8800cc0014e440064800c622002b800100d001560011c8800a80019e440052800f6234e20300174d0087214e2020039cda7100c016e6d388040528469c40100469a000c425f808002a1a00a5425f80600181b2fc02802711011a212fc02000e4d97e00c02be8cbf00405b8465f80100a69a06a0c1e600902a01a080ec1a9409063c1ab6404835e3108852097e04814eed4bf004010268798120081343cc0100409a1bd8100600d0a200c03ea480de0c08dc2404e0483cc0601f55414409001e1a0a20180415503cc280078680ab1403cc240c57681e602003c340a2030082aa02885000f0d0144240078680a202003c340330a006c1203784403601007c120144481153100a20400388803612036c4400d89015c2217f440006390c091a0031b000f910018d0029c8800c64018c44005a8002022002d3002391001690033c8800b4401ec44019283cc000022234056a601590802e208d4a00017101002d200495316c800006012056430086440184844bf0000c2409e600002eb3408346010c8802c4085b200011a01009798012c2002d020f300005ac040ef4600d20802c4081e60000d68103091800de2032a0002e20206123002ac405b200054c140bc16005d0808dc000072281848c065400029408288000aec240e016025808025b0807980014ac1019810025e100a20002af02097230069c40153040144000b88080d388010e000ab0080d38800f3000ab0280bbf001d71001c81002880007082067010021c000370200d8500a8c4009004006c000150080288003ae04087ca00bbf0003600163e480c40803320800360019c010d18a8168040267062494840018c124a40800b4002a0340051001501a0612300a8c20007e0020404002d0061c1a000d802420d0004800078a83100c00600800048003001000210055c68a34540a4a200003c02e98d0001b0066c6801e1000015000844801e100000f0044c68000480106340000c018b1a0000580ab8d000028066c68a34540792200000484458d00001c0354480000a029e340000300831a0000080c58d02ac19d0a62151bc22a3780⟩
def w5 : NamedWitness := ⟨.typeQ,0,[1,1,11],[3,3,3,3],362733,[2436,2124,708,708,288,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 18 403 0 0x16222c3100000602000c22c2a4000b102000c12c238000b102000c12c1cc000b102016222b8f0000060a000c22b884000b10a016222b818000060a016222b7ac000060b46520005b85a2a20000182d14380000c268794000060343280000305a1790000182d0af00036c16850c001b60b41420005b85a01a0000182cfff80000c267d74000060b3e1800003059ef10000182cf6b00036c167aec001b60b27f20005b8193720000180c9ab80000c064ad4000060324c8000030192490000180c91700036c06484c001b60322e20005b8190ea0000182c86780000c0640b400006031fb800003018fc10000180c7d300036c063e2c001b602016221d664000060aea24000030974f70000184ba2a80000c0400184398880016215ca280000612e4de000030971cd0000180b26a00000c2592e40000612c498000030962310000184aab700001825554c0000c0aa5cc000060952cb000030480030838d90002c429c2900000c24e0dc00006126f2a00003010006106ca2000588135ca00001849ad780000c04d43400006025028000030927f9000018492c600000c2495c40000612315c0000605189300003008b1300001804582c0000c032ad40004f2100b108e9118005881b2758005884d93a6003d8265a76000b1132d3a40058890856e0011d4bccd5002c4456cea8016222147540018cd02132811ed400c9cd00f2a004c2880435000b146cee0800d09367702009d89a5cc2001a44d2e60c01622421549005892f331c80b1115b38e405888851c72006334084ca047a7203273403c390130a20109c802c5100d20962600002041aea800009c2809a88a2000007562d05e000240067de00021f0b3c68000900901bcd00090124b4000105c323180009005904800087c0c78200024025dbe0000b112eb6800058856f600002dc0b70e00066625b360000b712d7280010c8554cc00075c4a9220003ae254400001d7129f7800333054e7800075c0a69a000a9804e8e0001cb1271e8000e58932a0000744298ae00066624c060001d1125da80019989180c00075c48ac20003ae245100001d71225f8002a60111b800075c0883a000a98244020000d08219f200085e90bb500042f48496800091a4215400035520d4a0004f2104380003934820e800001a410080020aca07ce000714103b1000060281518000b40406c00010392032a00029a9017a00038a080af8001c5165fc800016a32fd200023b188c20000b40c45c80008ec5e663000b962042641a9a3001099ab6718013b114c08c00ed98a5fa40008a452fc900162225b2480016310f3b4000b1887992002c44432bb003176a16d58018ba10a38c0042fa80c30c0297c811e9800fc0102132811c58002ca508de400ccc08037f4065ac007f22832b20066604145b0023f6a07c9800eb8d05672807a5800192503ce402a302814760047eb4052b0059942028c80546010109a801e1800c31100da40028288060c0018344022e000c1a20109800205100558004ec8c4590800d24622c600048231162400349188b0c004688c45830027644067e83cc0f001083410b0801ba8c6a51e005344ad90f00525452fc7806b42297e06002c510f31e00162887981800b1442882400692a02a1b0237780365520f31200348906549000584832a18002c541447800b1120a21200348903cde01e00481e6180162240a22400692a028bc00588d01443002c4681099400d9e00588880b11400a3e006ea880b114006de005888809fd40037e005cd883f4940df6a00035402eb0d97e02c01a48cbf0100090465f80600692200d2425f8040162132fc01009d91026f60f3004803fcd042c2006ea31a9409014d12b640481b01106b42097e0480ee8d4bf0040162887981200b1443cc010058a21440180349500b11811b8482028907980c01a44832a06002c541950100161a0a20480589505100c01a4a80c71403cc2417c8481e6020162540a2030069120288480588901440402c4a81099400d8240588880511204d7440588a00361202c44400d890213220fd25037da8000c720bac3403ae83cc00000c634018c601f208036008d4a0000e28100d398b640001bcc90084180c42200930225f800051c04008a61e6000042f2403cc6025f8801dd085b20000ee811e60001134480684c0778900336103cc00019b020294301a4c406540000ea04052860349880b640001d4280948c08dc001458480a50c021310038210195000121020a20002a609011a2804abb01fb94010c8403cc00086408144000a98240c186046e0801d7080288000eb8100c32002c42004380002402018640058840079800048140360000812202c1500861800510001fe240156800438003600408faa007210006c00049e480288001f2040e88a0115900036000b10480f9140052a001202006c02000d800360042e56a068d7006d998a16d100063050b682002d0011dcd00144008ee681620c000fc0095408006c00132441b246000184000b4012b40805a140006c016a4681099400048005046802dd406c91808d61000090046b02180c501a3480000f011343402c480000d80306340005401a412002c400003c02131a00de500002400bb9a0426300000c00f3120162400000a01831a1b42501a3480000121134340000701a412002c400000502131a0000180954d02131800000807989043519fcf0a0df3821d8200⟩
def w6 : NamedWitness := ⟨.typeQ,0,[1,1,13],[3,3,3,3],7770,[60,60,18,18,0,0,0,0,6,0,0,0,0,0,0,0,0,0],unpack 13 410 0 0xb23e000305b223000301b1d2000249b1b7000249b08e000249b073000249afb6000305af9b000301af4a000249af2f000249ae06000249adeb000249a6a4000245a689000245a15e000545a1430005459ed60005459ebb00054597740002419759000241922e00054192130005418fa60005418f8b00054169e400024969c90002452d240002492d090002459894000185a8048001e989da5000c97aa9c000695c49c000693de9c000691f89c0006988ca40006d799aa0024d0a3aa0024d010d400131a81e2001e999091c00c97aa91000695c491000693de91000691f8910006997f8e0006d7998e4024d0a38e4024d0126e00131b130000309aea8000309a200000845a0bc0005419f780008459e3400054192d0000841918c00054901e2241200003063c10001505bd80000335b870001225b360000305ae500012058ff000032585d00003255330001825491000180544000018153ef000452539e000183534d0004534ca80000314c570001204c060000314bb500012049cf000032492d00003046030001804561000182451000018344bf000451446e000183441d000451662e00003266274000326262000032625b40003253320001e253248001e253170001e253098002714b9a0000c24b8c8000c047ce00006247b300006244020001b243f48001b243e70001b243d9800152438f40001a433e40001a42ed40001a424b40001a41a940001a41878000324180c00032410e0000da410740001a4012804020009c103e70003690396000481037b0004850345000189030f00012502a30002a901b00004290195000069017a0007e1015f00036597f2000a85012325fb6000c165fa40012365f920010b400cc88c20009010093222f6001e0622e400123622d20010b400d06a68c000cd6a5240030d4bfb40018d4bf6c00a2d4bf480030d4bf2400d2d2d9240024d0f3b40024d0f36c00aed0f3480018d0f32400d2d0caec000cd0b6ac000cd0035028e3000ab423790019b41959000db414a3000ab4145b0013b40f5d000f340f4b0016b40f390034b40a3b0013b4054f0001b4053d001b34052b0022b405190034b4044a000c1403de000c5401940079003c3000784032a00070407f000c18003a5008b800c85006e40030100558009d10038400645001f800305001d400305a7118000c9a7112000c900940006ca710c00249009429c41800c2622c60004b622c54001b622c48004b4055088b0c0024d88b09001ed0184222c18007b622c0c00ab406107981e0042d027400f0c6a51e0030900c4007ec5b21e003094bf1e0186d4bf1b0006d4bf0f000cd4bf09000cd4bf03003cd0f31e003cd0f31b0006d0f30f000cd0f309000cd0f303003cd001d0288780123401f4027302377800c24054c0511e00129007d00f37803c340f30c004b405178004b40510c004b404aa00032404a880032404a700032404a580062403ccc0032403678012540360c00924028f8015240288c00c24021cc0092401b780062401940037e0018904b5012d0001aa02eed001980010d001920010d000b70004d000420010d000270010da7102000c9a7101800c900940006ca710100249a710080a8997e020012d97e01c012d97e018012d009325f804015265f80300ab40b5097e00801ed97e00402ad01841e6009015340a9004231a940900c240490021316c80900c252fc0a001b52fc09063352fc03006352fc0100f343cc0a001b43cc0900f343cc03006343cc0100f3428809012340194027302370900c2400d4051024054d006500f30903c340f301004b405109004b405101004b404a480032404a460032404a440032404a420062404381003240360900c5403601009540288900f240288100c24021c10092400d890062412d404b40006390bbb400634004340063200434002d10013400099004340009100435e600001234048c00f2009c46a50000b4101e316c800006240b4c00f2008444bf00006c100f30f300000624078c01b2005442d900006c10153000c81e6000054102a3006c801b103cc0001b04090c0092032a0001504090c009202d90001514084c08dc000249016b01950001e14030c05100009c9031b00e48015100f30001504048c02880006c9034b0084801e100510001e040438003c2403cc003c24025000a2000c8902d20021c00061401b00026240144001e2403d400f4014080031000d80003040b0802010006c0020041a54033402b8c3b290006303b284005a002e340051002e340ecc01e10003f001e04002d0066340024000354178c02d10001b002a040494000480034d00650061006a300784000240078100940000840033427d407fc000078042340006c019340005401b240003c016340002400c340000c01934025000002c00cd000028064d0a8501f900000240f0d00001c06c9000014058d00000c030d000004064d00832b9882b810ad40⟩
def w7 : NamedWitness := ⟨.typeQ,0,[1,1,15],[3,3,3,3],761516,[5622,7440,1790,1738,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 19 412 0 0xa2a20000cc268a1c0003305a1940000cc1685e40003305017f88a15e00026416850c0021885a01a0000cc167ffc00033059f0c0000cc167bc40003301017f889ed60002641405fe227aec000990593720000cc064d5c000330192640000cc2649240003309017f88922e0002640405fe22484c000990190ea0000cc06433c00033018fdc0000cc263f040003309017f888fa60002640404fd223e2c000d94575120000cc25d3dc0003309728a0000cc25c9bc000330964d40000cc2592e40003309624c0000cc2588c40003309556e00019825554c000660952e6000198254b2c000660938520000cc24e0dc000330935ca0000cc24d6bc000330928140000cc249fe40003309258c0000cc2495c4000330918ae00019814624c0006609162600019814582c0006605a3560001560655a80005581a200000f2c240ba12282f000006859f78000bad2678d0002eec99cf00000c0266eb000033899a680000c0266490000338192d0000f2c264630002eec99048000bad263c10002eec98dc00000c01631f000033858b380000c02627d0000338576f8000be325d6d0002f8c96f6000085605b870004d7c96cd800085625ae50004d7c963fc0008562585d000215815eec0004d715719000135c102294854cc000747140c22214910000f2855100000fec2416e1213ef0004a7054e78000fec2424701134d000143413a38000be324e3d0002f8c932a000085624c570004d7c93018000856240e9820bb5000131c5273c0008560492d00021581222c0004d7247e9000135c903ef48180c00002f045610003fb011440000fec240527204bf0009158111b8000fec0441d000a5f496b2800000e25332000292492e68000a4924402000292490cf900001a042ed40000681092d00001a241a940000689040200043f240f9c0019e890396000467240dec00119c503450000ce240c3c001004101b00006a22405e80019e89015f00067a165fc8002378597efc0041d165fb6001c88188c20008de0622ff001074188bd80072205a949006b2454bfb400f60152fdb00906854bf4801081152fc900fb8c52d92401a23443ced00401850f36c024c0043cc900fb8c10caec018af542dab0062bcd02925408e2c0031b342379003c101029254065ac0031b141959003c1150177140516c00e7a0400d6d00f8a0012f6503e0400594040f5d0014bd505618c03d2c0113b140f3900f62c5028ec014fc14056a0016505015840059434053d0014bc5014ac026c104099530051900cfd81002b1000b64400da4009bd0402910005ac1006e400835440156002114100384008179622c4800e34988b0c00a8b2622c24005c8d88b0600e1824037241e607802c58d022cb006d3ec6a51e020f1256c878056191056b1009f58c4bf1e003fe252fc3c0006894bf030039934b64780066890f31e00399243cc3c0006890f303003993411fa502887801612d000d140a20900365240c91d00e8830237780656c908dc90001a242370c00d949000d140798900365240324501957800104d065490001a241950c00d9490547940511e005aba41442400dfc9053d9403cde02e12a40f30c01ac15028890037f540517801ac0901443006b03404a58010fc901b91400d9e0037f44001a400360c01e28901497400a3e00118c40288c00dfd500873001cca401b7800afc90037e002d9241c3650190540006a80ae60d000ff00293d4002dc008b2d97e018038d265f80402a2c997e00c0365265f802038611009eb07980240b26b4060b401d1031a9409083c4902f32c5b202408d2a409b2312fc090db9c94bf014001a352fc0100e6492d9024038d443cc0900e64d0f3014001a343cc0100e64d04bc740a20240584b403655028803000d0903ce5403a20c08dc24195b242370300069508dc040365240034501e60300d9490654240365541950300069500afd406540400a62415525014409019bcd05100c037f241cbe500f30909d08903cc0406b0240a20300dfc901442406b0540510101ac09012908043f2406d3d00360900dfd101b91400069000d80400a62402aed00288900dfd100a204037f54021c1007329006c2402aec400d8900b235070d940641500018e42b9834003f100e74d000b440336340009900426d0002440109b4037f4006f231e60000108c901bc8c0472c8049dc46a50001277040433316c800053789044b4c08094802dac44bf0000b6b04006830f3000038b09044b4c05f3c80257842d90000b5104015a307980005edc9041e4c0bbc480117c40f3000045f041249301b802032a000115c104924c06e0080b64000457140e883017b92023700006c010478cc02c1c40654000b0704144000729890498cc0c438802d24403cc000b49040a20007298906414c0abc0802c1c40144000b070408c320043800217010230c800f300085c14037f400288004c1490018280087000d5984004c5001b0003ce8900510006bc1406e45004674017ff20043f1000d80010fc1002d14009f8803f984001b000fe6043c07501905402b9830006304aae4500168029d334005100a74cd04f34c087744000fc0180e042d863022ab10002d0061bc100090003365436493029dd10001b00574410449d40029900004800bb9b400a65047bd30270410000900a45c10db6d40f05b00001e02081340dc2300006c000d0900d95400015003a7240003c030a6d00009006eb340000c03770d03708c00002800342435f4503d0e402070b0000094aae4900d95400001c03a72400005030a6d00000c06eb340000103770d02328cbf62c842cb448d7980⟩
def w8 : NamedWitness := ⟨.typeQ,0,[1,3,3],[3,3,3,3],12769140,[77088,51840,17280,17280,40128,0,0,468,0,0,5760,0,0,0,0,0,0,0],unpack 23 210 0 0x2cd3000079e01b3310001e7806c31000021609b0a9000085816c23800025081b073000094206b8f000021605ae21000085806b81800025081adeb000094206907000079e01a4010001e7806865000021605a179000085816857800025081a1430000942067c30000216019ef10000858067b58000250819ebb00009420648b8001d640192130007590063e98001d64018f8b0007590068d5800273fc598ebc0016804663820002d01198dc0000b4046635e0005a01189d0000168046c9d600276001918d200260706a0138005a011a8042000b4046a00f0002d011a803600168046276a0005a011732c2401494264b4000149701918c0003900164120001b1f818f0400022d415d6d0000b7a856f6000048ae05b8700026c8856cd8000261c05ae500012f60154cc00028f8254400000319854fbc000c41a1534d00022bf0138f40004ec014ca80000a4b81315c0006cae14c060000a4b812ed40006cae24603000042c0912fc0008afc1441d00022bf05898800028ce0625b4000a338100669d088c2000bf400622f60013038188b900058a74622db0013391188b4800056744026524009fa811a9a3002118015b38c0032a04403ca24130230080ca050b6ac003fcc542d9900097f350a38c00a512540eda2501761c1023d3001ad90108e2c00290454196b000f8b950528c007df1541ad18500f93000999010068a1001c200888b18004dbe0622c54008be0988b120026074622c3001629d188b090026fc4622c18007e2517981e00cbc444097da401771821a947802118015b21e00fe64441790a412fc7804878010b6490027c0542d90c003ba1501f069408dde006b6404237240043e150654900262254088bc500f37803d38090546014001aa01535445a940b00e1c116a502803870440c8d0400bf4021a940902fd0056a50080387045a940100060115b2024021c0452fc0b01254114bf02804950440f442c12fc09034aac94bf00804950452fc01008d0112d902c0387044b640a00e1c112d90240018044b640200e1c112d900400180443cc0b01254110f302804950443cc09008d0110f300804950443cc01008d01108dc2c00312542370a000c49500c9a9401f2a8808dc2407caa14237030039df508dc08003125423701000eb3503cc240ed9dd405103003a15508bf8140018e41a6644422fe05000081069991100b9d10000948800952846a50000ea60056c8000068891006121002a348802a34844bf000051f0040dd5a20b640002462851e600003444140ea12203cc0003a848500af6880b640015d1a1423700043c20906540010f0814011e25004e421014400003ba010083594048468803c408403cc000846c0401dc4500a200011598505f79c8053ef8401440000a8f0402880008701100360007803543fba050006301218f11001440047b844002d000a951100024006ec854593285033c184000078250e9090001b0047b8440003c00a951100fac140000300301844222c0501abfe401142430cd2d82000009334b605003cf10002d00c002d00800001c00b4014009184007caa300000500c9609005b2d000000c020a91400001012a81103d038c6b20e0893d020494ebb80⟩
def w9 : NamedWitness := ⟨.typeQ,0,[1,3,5],[3,3,3,3],6332997,[32280,25056,8352,8352,5460,0,0,0,0,0,3132,0,0,0,0,0,0,0],unpack 22 372 0 0x2c8f80009e103644600067801b1d20003cd84d8db8001e6c26c5980001b90b62960000dc85b08e0003cd84d8398001e6c26bed80009e10b5f3600067801af4a0003cd84d7978001e6c26bb780001b9035d860000dc81ae060003cd84d6f58001e6c2690700001f50b48020000fa81a19400027840d0bc80013c21685780009e10b42860004f0859f0c00027842cf7880013c2167b580009e10b3d760004f085937200013200c9ab80009900649900004c803249200026401922e0007cd40c9098003e6a0643a80004c803219e000264018fdc00013200c7e08000990063e98001f35031f16000f9a81751200006e42ba7b800037225ca280001b912e4de0000dc8564d400006e42b25c80003721589300001b912c4620000dc89556e0000dc82aaa980006e4154b9800037212a5960001b909385200006e409c1b800037204d7280001b9026b5e0000dc81281400006e4293fc80003720496300001b9024ae20000dc8118ae0000dc808c4980006e4045898000372022c160001b901a3560002dcc2d1a68003b221655a8000c6c0b2acb000ec88598c7c0027842cc5660013c2140109e22e08600166e06c4c4800c63136261e0021d89aea9200318c4d7547800876265a7600242703500900030f0989da8000c3c480414100082818f33540123ea16a6aa01034d0851d50018785423da8008282a01e540061e15b3b820015542d9dc0c0166e169730800af08b4b9820059b859909200143a48018a2c97f8e0009032cbfc680166e15e6639012978a03d2c31a9a3903d2c0a01e1c80f4b150084e40370eab52902010a4456c88100828221444080cfa950512040248aad8980001ffe16baa0000f3612001f22006e702496800012960646300018f00a024661241200012e4031e08000c78058dc000007380c59c000039c25e0f000082802eb6800059b896f60000a63e0b70e00044b225b3600009e112d728000d188954cc0005a544a9220002d2a0544000036438a9f780023c2854e780005a544a69a0007eba24edf00010500271e80009af8532a00004824498ae00044b224c060001209125da800112c89180c0005a5408ac20002d2a0451000016950a25f8001fae8111b80005a542883a0007eba269f340004590a010f22226200001c502008ca2225b4000a320a984c0002460500478903f120001f1451eb1000135c488040001788142ed400030f12080400048c150030f2803600001878188c2000f318080e7c0488bd80102a80c45da000b760622e4003bc4031169001b2d017998c000a082808b50c02dff08d4d18013a8810142ca09811801a75454bf6c0086400a5fa4001826052fc90032d3021e6d800f73810f348001f5c2879920065a60428e30018782a144d8000b4d501b4b2811e980028c8d079ec0005a6a829460030f054145b000169aa07c98012139503e04000828a814760002d35403c3002b72aa0175800da5950084c00bbe6a80402000bfd5401b900030f2a00ca8000f555004ec0085f2ad388c003d262622c60030ed031162a00c6a8988b0c00522c0c458300129c040828063528f003d98240414062d90f00042da401827801c8c0c00b6f5097e3c00ff7814bf03000f9c0879818007ce0437b24005cd2a16c92005f5950b643001b24a8510f004d0454102cca046ef001878342372400df52a0ca9200a13b50511e00a320a8339a9403cde002e68081e6d800de3540f32400b4aaa0798600819150145b001bc6a80a24801695540510c010322a01e9c0028755010502801b3c0061e1100828280147c0020a11006de003918a801bf000414545da95a0283b1005076180035404f7101a7102804fb04802cdd0a710200143a6d3880c0166e169c405001080b4e202009af85a7100804fb04813d04c01bf790d4a04822aa0500634a0b64048050dc902f17a00a2f630010e6425f812029d61428809028aa2a144018024b55045032811b8480f4b0d08dc0c00696a846e0200414541e60300496aa0ca81800d2d506540400828a82881204d40540f309059492a04bb75003609001052203b6750010a4800511200e1c2401b0901f3b2a006c480ed9d50abd3a80031c847d60d08874280004084b5d11000c92000234300032443cc00002a0614015cc6000780802db108d4a0001d40010063b58035f4216c80000ef1ca017883010134225f800075f6040305441e60000173414053d06013ea842d90000c72c08022c8c1e60000af38280d6e0c03af2081e6000189f010115698057331037b00026a9020276030039b4405b20008f341405afc6006c908005040811b80010e60100e6d100ca8001e5a0505100007ebaa8041414016bf18034622013368201e60005fac040a20003f5d0a0446430039b4402881840144000f138080870001d555401080a004770800f30003cd82806c000034b540739ba005100018ed44021c00152d0200d8000d7d15005100009baa816ff940148b2000aaa2000d800030f02017c450006c0030120211cd050121388062940c0018c0d8cd208020a1004ebd1800288001ec0501dcd18001f8011b981000b400ff5a68015494046951803c6c10001b0026a902000900021e1505a301801c1410000900383a021427a5039a4480166e0c6e2c2d00003c18a1b81020a0180003600f738900c64a00001e00c3c0d00009002beca80003000e1e5403c3ca014640c0000300173408000160039c3423fe8a05f851000002422f74680000a0190534000030002f2a00000807878d0311718d53572385b7b22124780⟩
def w10 : NamedWitness := ⟨.typeQ,0,[1,3,7],[3,3,3,3],27564,[204,108,36,36,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 14 237 0 0x14838000781a4010003c0d0ca000121685e400091342bc000485a143000242cf8600012267bc40009033dac0004859ebb00024280304922e000900809049213000600809088fa600060080908012091f16000301a3560009c2cc63e00121662b300090ad4d5402a010a3aa0030acbf7f000c140a283534720211428e39004aa00c224b4000150a00c124120002102eb680004856f600007e2b70e0004825b360000912d728000d8554cc0000c2a92200006154400001982033113ef0001f829cf00001894d34000c009c7a0002414ca8000121262b80012013018000480976a000480460300003022b0800018114400000c0897e000600446e000031220e800180189880003c4c4b68001e162308005a03117b000a816a68c02a0281bd04c08c01022a5fb6002e042dab0010aa147180109508f4c0108a84716001e54196b001caa07c980181503d2c000ca80a5600065403c3001b2b1163001f8988b0c00540828886a51e00c00ad90f004224021825f8f014ba42d92400aaa1443c018d504fa805a202377801b0211b920061506549004ba8288f0054540f3780842a079860019501443000ca806cf00125454ca000d5008a45a940b0090ad4a0501989021200de21a94090360ad4a03009056a50100242b5280406625a940100c0ab6404809094bf02c0482803084bf0280d828115007b1097e0480fc54bf0180482a5f808024140b4825f80401e152fc0101e0a5b205804892d90280cc496c81203014b64060120a5b20200485009205b201015052d90040302879816024143cc0a03c121e60480f050f30180488879808024140b4807980401e143cc0101e0a024202370a0060a02a5006c4046e1203614237060061211b81804950092811b81003050654280544832a0c0062419503007aa012501950200312084500f30900c1207981803d503cc0400ca80a2120065405103007aa02880801950db280031c8121101228001fd0018d000fd8028a8007e800a54003f20132a12650000810692200021001950000f8018a8120801e08d4a000138100c20b64000030504810060112fc0000c0202420120216c800018047980000f12042203cc000600a078202d9000300a066202370001e0a036200cc2032a000060405aa02880000624024a02a0804e0807980015010288000c02836080144001c828051000485401b0001b2a006c001f95001b00006a8a694087200031803d8d015200d230005100060a03640002d00360a000d80221502d2810230048200012003c044c8a0a99001218b7620000782d90201e400006c00f120001e006d1000030078a849940602008a30000093991200640000070241203630018400000a05a14024600c0800000c04828168c0000040a848019407b18cfc23d08230000⟩
def w11 : NamedWitness := ⟨.typeQ,0,[1,3,9],[3,3,3,3],10349580,[50400,45576,15192,15192,5268,0,0,264,0,0,2256,0,0,0,0,0,0,0],unpack 23 460 0 0x2c74800006d89b1b700001b616c31000006d81b0a900001b60403b5822c23800032b8500ed604b0730000cae06bd2800006d89af2f00001b616b8f000006d85ae2100001b60403b5822b81800032b8500ed604adeb0000cae04024c0129a90000885010076b08a68900029281403b581299b80002df010076b08001c504a65300022140686500007b785a1790001ede1685780007d885a1430001f62167c300007b7859ef10001ede167b580007d8859ebb0001f62165dd0000b640197590002d90065cf800053401972300014d0064fe40008d1819372000061e064d5c0001878592b50000a86064990000187819249000061e0648b800143581921300050d60645c40008d18190ea000061e06433c00018781902d0000a86063f70000187818fc1000061e163e98001435818f8b00050d60401dac21d66400004c817512000013225d3dc00004c8974550000132040013221cc4400076b05728a000013225c9bc00004c8971cd0000132040021c200107411a7900005a601004a40469c9000169805a6b800004c856993000013215935000004c8964b9000013215893000004c8962310000132056ad00002df095a990000b7c1555b80000990155530000264254b980000990552cb0000264240013220e36400076b053852000013224e0dc00004c89379500001320401dac20d94400004c8535ca000013224d6bc00004c81350d0000132040071420b49000088501002df082d090001dac14b3b800004c892cd3000013204a05000004c8927f9000013224963000004c89257100001321477d00002df011dd90000b7c0462b8000099011893000026404589800009901160b0000264068d5800140d05a34d0006e521655a8001a5e0595658006de016638200011a1198dc000046846635e0002341189d0000194446c9d60005b5c100ed608969d8003b290401dac21d1c7800360010021188690d8000d8004b13600057189a80480008d046276a00011a1188c3e000468456cea8003b5910128b940128b8c0a3aa007a92840154cb023da804bba01010d4000d8c4402f280016c910050a0005b246cee0801f3f85b3b81804a0a16973080052505a5cc1002214140055cb0330380013b650cc0d801b5414018a83028e39009c78501e9f0c08f4e40663314049b8005d6d100f0e40492c4402eb900925910084e402496469c438000a0917982040492c45a94810071c515b2204058024403654502888100c5d0901211b408de0400bb9a4006b1051a0f100f8ac4b13000043fe06bfb0000cd20100ac448aea80002f4f16b590000cd20100a8008a2000000813167de000029281007908800e8fc492d000036e004023222246300008718590480006798063c1000113a0575b4000229815bd800007b7816e1c000775e05b3600007b7816b940005a360553300014058552440005016154400001405854fbc001019a1539e0001405814d34000e47204e3d0000ff00532a00003c0614c570001dd78130180003c0614bb50001dd785180c00050160456100014058114400005016044bf000391c8911b800050161441d000391c85898800008d00625b400023409100800001742438f40004110900691880bb500019c814001922024b400011a0106a500005fa0410e0000ba78904020005e50040ec40004ad09037b000089a1406c00000c60900e071088c680010743623080004c69188bd8001ae24622e4000e239188b480040564622c900008d117998c004f2944076414004a2e31a9a30015ed055b38c005dff453023002fda910b6ac002d120405da53023d3001f2cc108f040003cc542379001f2f05066840003cc141959001f2f010528c00161a54145b001ad78103e4c00ce2e340f5d001d490103d2c0092d0040e88c500f3900110a01028ec006b5e14053d001d490d014ac0092d0340519004b2d010128b94017695000f0c0012481403690006691100d38000abc4402eb0011b81100894001b99440213000ea611a71180001e02622c60007140188b0c0011a04622c24003163188b06000435440ad2b41e6078007290d0388e1001d6a0c002af086a51e001a5e056c878048f9114bf1e01a3f7452fc0c00ed6112d903000592c43cc0c00ed611004c2080dec9000468042d9240072d890b6430024900402c82302377804fb00908dc900487e2402079501952400e1e490127ed40511e002aff240860a300f378052e30903cdb00718854037bc200f3240011a0103cc3009354040516c01c620901449003c24240510c024d50100f181400d9e002c8244028f80077b9100a6514003b590006de00124824007380012d9105dba14106c7b0059280c001aa053392869c40a00bad91a7102000a4a469c4060036a91001b010a710100492c169c40300230b1a7100802eb6469c401000b291018601079802401944340cb9a4009d2c31a940900f0c055b202408bce452fc090542d110a20240093454004fe5028803008850900b1c0c006820808dc2407f801423703003b1150013f9407980c022142419503003b10d0510240133054144030061395011a01401b2d0c002f68803cc2409348140f3010027f0502880c0184e54051090027f05014404009fc14061d4500360900ff01100d80400468440315c5002889014c41100c1e14006c24044ac4400d89015ff110018e802eb6341f736400063908b200d0018e0006dc440063600247110018d001ce44400632007c91108b2014000204197b844027c941e6000004ad0d004ad0c01e0c0801bbd046a500009b700404380316c80001df285004ef0c012bd0803fab044bf000090f0040204030f30000108185009d20c00b520803576c42d900006add047980002ed28500c240c0088808050dc040f30000582c0402d5a3000e76202d90004b4685009630c00ef70808dc000a6b61419500042078501e6f080510000650a1401d2850061683009354200fd1a100f30002098810288000dec614064803007c38201309e100510002002810025994010e0003e464402a304003cc000d7e890058214016db9000a20001f1a24021c001a3281010ce1400cdc90006c000068a240144000b5c810256e140198f1000360003a7424020d050004d4400547e20024c010006c001d6e810676b1403d8790079bc0c65902840018c0a913a040051000abd8d01b7e0c0202504000fc007c2c041176c30002d001e420500f21140006c00be683400120000e1150004b140380e8c0329d04000240037c80400084011dc0d0f244940814690025590c0001e09fd8c04090fc300006c010e1890041d10016620c0000f003df20400b25500002400ef70d00622940000600115e4407a10300c0d8200000c00ecd01006139000002c026b534268a4501460240000090658b0d0011a0c00001c0175824000050123d8d00000c01c7454047ee3000001006b409020cd0cb6e6c8863e05842c82480⟩
def w12 : NamedWitness := ⟨.typeQ,0,[1,3,11],[3,3,3,3],646968,[4668,2676,1002,822,2202,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 19 252 0 0xb34c00024926ccc40009241b0c400019b16c2a400066c5b08e00019b16c1cc00066c5ae3c00019b16b88400066c5ae0600019b16b7ac00066c9a41c0002490690040009241a19400019b1685e400066c5a15e00019b16850c00066c59f0c00019b167bc400066c59ed600019b167aec00066c593f900019b0648b8001e0c192130007830645c400066c18fa6000783063e2c001e0c1759900019b05cc4400066c138d900019b04d94400066c1a35600087795d22300066c1b27580091e265a7480045c108f6a00b2b04edf080066c90cb7e001711401565023d3901b5455b220400fac64b400011dc190480006a985d6d00006e496f6000018305b87000132056cd800015015ae50001254954cc00006c1549100000e495100000039253ef00022e094e780000391534d00022e0538f40001b924ca800005405315c00049514c06000054012ed40004951460300001b0515840000392451000000e4912fc0008b82446e00000e41004688107400079e0626200009241896d0002490401e1c22308001c80588b900026444042341a9a300121854c08c0087f442dab0009b550203440a38c0053a0423d30035d05065ac00b2f141959000230503d2c0037e140f390009f45014ac0037e5405190009f4500f0c005914402884222c600174c188b0c0026445e6078018bb103c6706a51e00672256c8780247914bf1e01aefc42d92400a6090a21e003cf541f3b202377801764108dc900501241952401da4900d0f403cde01ff3a40f30c008e41014430023904036780068b1036e54001aa032d945a940b00cd85002d10002c486a502807c8140a2940087f21a9409021fc56a5018019b45a94040028310093d06a5008054315a94010081d15b2024012ac52fc0b00cd85002d104bf0280a6e240bdf412fc09020d054bf018019b4400b4412fc040073894bf00805eb452fc0100ff112d902c019b4400b440b640a021e492d9024020744b64060066d12d901000a0c4024f40b64020150c52d90040207443cc0b00cd89002d100f30280a6e143cc0900ff110f3018019b4400b4403cc040073850f300805eb443cc0100ff1108dc2c0180140013d02370a0128a903c6c808dc24053a142370600600508dc0c03f9240117202370200e7c508dc0400d2141950a00cd89000a8806540c024f141950200cd85051024014154046c500f30905d98903cc0c01fe240f301001c9501442400721405103007f950144040072540288900097103fcd40018e423c144045340003fa00078d000fd8019b44003f4001351000fc8045d44002da00cfd1000b48033f44001ba00ae510006c802b9440009a0046110002480118441c56500008104fb110000f800894400026003375000038001544003340056420056411a94000252015b20000232c40996212fc00042fc5023dc82d90000b7f14798000119490290480f30001014142d90004ef0508dc000eeb141950003bac50510000831240fc62010dd100f30001f74102880008311410062005100061e8500a20006f34401b00013f910036000bf144006c0002e9109bd14105cd004818c3ab0c40018c0af8004003f0019385000b400b2f44001b0023cb50261d40002401a1614440150310b4003543000078209f410033500001b00807240003c009a1100ed140000300b672417fa5013834000009032f4d0068500003cc00d14800001c000f140021400549300330200000501b90500d50c00678800000c04ef14088e3000001023345059b8cc0a6886c68441977c0⟩
def w13 : NamedWitness := ⟨.typeQ,0,[1,3,13],[3,3,3,3],1275658,[8172,6704,2248,2228,740,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 20 476 0 0xb23e0002e30b64460005c60400be10011684b1d20000b60200ba04b1b700022d0362cc00016c06c52c0002d808045a22c2380005d00802e812c1cc0008b40d7db00017185af9b0002e302005f08002d8257a500011681008b4257978000ba01aede0000b6035d8600016c04022d095c0c0002e804022d115bd60002e814022d1000ba04a6a400022d02011688005d02534480011681005bc4533700022f85008b4453298001d085a1940002e80b42f20005d0168578000ba02d0a1800174059f0c0002e80b3de20005d0167b58000ba02cf5d8001740597740003a1032eb2000742065cf80005d00cb918000ba0193720000bb0326ae0001760649900002ec0c92480005d81922e000689032426000d120643a80002ec0c86780005d818fdc0000bb031f82000176063e98001a240c7c58003448175120000bb12e9ee00017625ca280002ec4b93780005d89008b4434f20000ba01008b4234e48000ba0169ae0000bb0ad3260001761593500002ec4b25c80005d89624c0000bb12c462000176256ad00005d04ad4c8000ba05556e00017612aaa60002ec254b980005d84a9658000bb0938520000bb12706e00017624d7280002ec49ad780005d89005d04169200011681005d041684800116852cee0000bb0259a600017604a0500002ec493fc80005d89258c0000bb124ae20001760477d00005d028eec8000ba0118ae0001760a31260002ec0458980005d828b058000bb01a3560000b90b469a0002ea1655a80002e42cab2c000ba850117424c686000b88198c7c002e80a01d08498b5c0022d0331598005d014005b08b82180045a047d4300016c28f9ae0002d81b13120022d1200ba88aea92000b8032d3b0008b404022310d21b00000a04022310589b00000a06a01200075c4bd55700001090b4ae0022d12008b5088ca40011b820117d40a3aa0022d0201e540023246cee08002e42d9dc0c00ba85a5cc2001750b4b9820045a1664244005d84bd548800bb095c49100176127bd22002ec247e244005d84cbfc7000b785002f064bfc680119057998e403438ab671a001781479e34002f02866070005c8d0cc0d801780a1471c808be14022fa801e1c8045f4400b8214e2400018625e6081008aa8ad9102022e510a220406912a08e7d4001ac40e8c2362600008b416baa0000e704d100000117859f780001710325a000116c06463000115c48097a124120000cec0c78200022b8975b400022d0adec00005c605b8700025c04b66c000171896b9400073d02c7f80001700585d00002e00aa6600039f89524400073f02a200000e7e053ef00051602a73c00039f854d340012250a747000000c14e3d00011802995000028b05315c000970026030000a2c14bb500025c00939e00005c0524b40000b80a3018000e7e045610001cfc08a2000039f8512fc001225122370000e7e1441d00048940d3f40000eb85002f8444c400008c811f89000119122010000527243f48000a4e4805502038f4000014085da8000f789092d0001ef120d4a0003de1410e00004c4480258201074000014282010003b48503e70002760206f60003c6140d140004ac480d80000df0901950001310a02f40004ec04057c0009d80cbf90001938588c2000b200200b68c88bd800dd10b1172000a680622d2000bc40bccc6000c1d10117283534600157854bf6c0094a0297e9000d0c452fc90031d00879b600406810f34800008221e648018e80432bb0005f0085b560022e81002b0a051c6003460508e2c002e12a11bc8018ba04196b000b846832b20062e8d0528c00c5d0a0a2d8015c2040f5d0022a8081184500f4b001400681e7200cb58d028ec00ae11a029e80115414052b003708280a3200cb58500d18a0078600117d100c18001550201098002e10401b900053c2802ac0016985003840016e02011b88a71180017b03116300076404023520f303c00d143409312005730c6a51e006c012045f105b21e0063612080290002ac625f8f00bf7094bf03007ab821e60600f570402dc2800028c0dec9000050216c9200446542d90c003980810d2d028878004646809d5d0045f180ae84808dde002ef0211b9200cfa2419524019f4481938d0144780046468244a500aeb18079bc02176a40f36c00d9ca81e64802dd1503cc300bbf12028bc001b2040516c00d9c080a24802dd090144300bbf1a000114008b48006cf001a589006de00120120039c002de2438ad280ba3d0001aa02dc21a0004e01751369c40a00ea8480178429c408002d84d3880c00ba89002e08002ec329c404005e44d3880401d509008ca83cc01201e80d01cea8015cc3003fe90d4a0481733156c8090299a88240f400b3d9097e04812cf1437b0a0000c286f60c0001890dec0800031214404804643428803005f8a80d2c5006911801718808dc2400ad0a11b818000a241e603005f8a832a06000289051024045a2a0a201802f2540999a80334c803cc240a2d0a0798080450140a203005e4480a21201140501440402280a02525001702404a48002e0480948c005c0901291000b812025210017024045f2801b048045a44045f2801444804642402881000144803612022f89008c88001b120119090018e8011a1a0888d4048c88068a630006391e5482800c68008b8d0018c8011a1a0f99d40002041ba922005f1000a5460036c21e600000bf828017c300740100688046a500009880203178c0174442d9000014e8500fe86005b22014410897e0001430040246107980000b821403fa180879442d900009a9823cc0001d3a14068d980c76c40f300005b10202f00c00bc8405b200090505017806008dc20237000281c2832a000a2a85040344028800010985008cca00f9e300dd61009d48403cc000751020291080288000cfe0a042e0c0319c402d8c100510001d240802d4400438002614480798005778900a200123212010e0011842403fd2800d80013a2240144001178080dd450058020006c00272c240d2b1001ce04001b0005c9020c9ad4037248000c6012024d037486000a2000c7050114460588810003f00099c081d3830002d00a5b8280048000e6d5004f4a01fe030266708000d801e6c04067e2800090005f8341140181cff040002400ad2021960940c03d800af4314b4c100003c10876040ae61800036008ea24068c180001e0119e04011ca800012008b43403a0a80000c001864408b918040f080000300c520200bc9000002c00b81a1122d4060008025cc3000009501a4480000e02310901a3060001420000050000c280000601a3cd01a446000002011805025c06151ae22a2f588e5b700⟩
def w14 : NamedWitness := ⟨.typeQ,0,[1,3,15],[3,3,3,3],15240,[138,78,24,24,66,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 14 222 0 0xa41c000240d2008001206865000060b42f2000305a15e000182d0a18000c167c300006133de20003059ed6000182cf5d8000c1403044917000210400c44909800330400c447d30003304030447c580021068d73000a8b46ac000cc598c7c00182cc566000c165a74800492b6440803090a220404ea8078892d00000c0802489048000360bada0001215bd8000078adc38000a896cd80001e2b5ca0002a05533000030aa48800018551000000c0a7de000480539e00003129a6800120138f400024499500000f04c57000150a60300003c12ed40005428c0600006245610000312288000018912fc00090088dc000061441d00024031310000481896d000240c461000780622f600168200c4001e235346000f052fdb00180a16d58012c508e2c00782832d60075140f4b002d0a079c800b55014ac00b4280a32002d1403c80090888b1800240c4586001b2415643528f000c056c878012220d5412fc780051216c92002490a21e0030a846ef00a8242372401092015201952400602079bc03fc903cc30036480a21801b541aaa021d003a9800354040816a50280a5480c7004f90d4a04813856a50180454b5280801695a940202952d4a00808a55b20240304a5f814054252fc0907b1297e03006054bf010030280fd04bf00802a4a5f80203014b640a0240a5b204806052d9018030296c80800c14018816c80403c24b640100c0a1e605015090f3024060287980c018143cc0400c0a1e601015090f30040602846e140242402da01d4808dc240152846e0c00c142370300312009502370200d8a11b808018506542803c4832a0c00624012a032a0401514144090062a0545003c401e61204e140f301006120288480309014404018a806c12003440aea012d00018e40ea68049400920001fd00c0d000fd8024a80794000fc803c88005b402a44002d20152a000dd004310006c8021a8001340034400092001a20d8500008105d220001f0019100009800ca80c0801508d4a0000d815b20000244821884bf00005c280c682d90000bd28f3000012240814079800073942d90004b0a11b8001c890654000e4282880003f2413e401bc403cc00048081440003f140fc400a2000b4140288000c22006c0018090902808d400ea61c5c40018c07200800a2003f3400680007e008d14019a00f10000b4016c2810d407e18000d80094500ca80004808a450d5281684000660000f0393040006c01c9a0001e00841000030075a831940482000004818cd005680064000660054800001c006280a8c006100000280d8500f180000180a850199800000811450319925a2148e20a5c0⟩
def w15 : NamedWitness := ⟨.typeQ,0,[1,5,5],[3,3,3,3],245976,[1092,1344,504,504,0,0,0,48,198,0,168,0,0,0,0,0,0,0],unpack 17 325 0 0xb2230003789b1d200009c9b1b700009c9b08e0000fc9b0730000fc9af9b0003781af4a00009c9af2f00009c5ae060000fc9adeb0000fc9a2f30003781a2a200009c5a28700009c5a15e0000fc5a1430000fc5a06b0003781a01a00009c59fff00009c59ed60000fc59ebb0000fc5922e0005641921300056418fa600056418f8b0005641a356000150d956a0003f0d95658002a0d98e50007a4598e08003cc15c10c0011451f35c0075e5b275800150d969d8003f0d969d2002a0da8048007a49a8042001bc15bf9e008d09799aa00390d6a6aa0053ad00f2a004515a81e2000c6599092000c697998e40444d6a68e40498d5b38e40696d00f0e40985500bae4019950084e401bd57982040444d6a52040a22d00da0409855006e0401bd5b1300002289007e12baa00000c0688000008a167de00008a164b40002dc0646300024f064120002dc063c100024f06370000081062ce0000813544000013cb53ef0003f60534d00037e044bf00037e2441d00037e262620000259402ac8896d00018056af20001aa15b8c0000b415b560005ac901d5a13320000481532480030a9531700024a95309800484a4b8c80006aa47e2400150147db800150247ce000060147b9c0003f047b3000004847ac40013b1479ec0003f04402000103843f4800175943e70000a8143d980019f965fc800076b65fb6000f7b65fa400046b65f92000afb62308005550622ff00384040c48488bd800e64188bb4016c8188b9000ea0d88b6c00dbcd88b48010ecd88b24010ecd6a68c012a8d6a524005c4d5b38c0040854c08c0165cd4bfb400426d4bf6c00e40d4bf480017ad4bf24014b8d2d924005c4d0f3b400426d0f36c00e40d0f3480017ad0f324014b8d0a38c000915011b8002115011280038d500f7800449500f5400129500f0c013bd50089500306001a414099d400bac0185c5008b80043150084c0111d50055800525503b5d0013b003fc0400e10005454007e00090d4007500054569c4600076b69c44800f7b69c430014d369c41800c1b622c60055504012cc88b15012b4104ce2222c4801dd04012cc88b0f00ca8188b0c012bad88b0900e70d0415b222c18006f0622c0c0415b5e60780414341c44c6a51e0146496a5030052ed0456316c878007e252fc7808b2352fc3c0010b52fc2403bd352fc180070b52fc0c0508b4b640c014bb43cc3c0010b43cc2403bd343cc180070b43cc0c0508b42887800245404a8800202404a58004a5403cd800795403ccc002dd40367800db5402f58018424028f801d524021d800735401b780033540145800b05400df8020d0400d8c005454006d8001454006cc0054542fd14001aa01140da7102000c6da710180150da710100720d0195329c40201e9269c40100a5365f8080031b65f8060054365f80401c8340654c97e00807a4597e0040294d79802409e4d06bd31a940902c51409e4c0375216c809002a152fc0909ba352fc05006ab52fc03001e352fc010195343cc090195343cc05006ab43cc03001e343cc01019534237090234540f309027c540360901cb5403601009f5401b14026420028890198140288100c054021c100a85401b0901cb5401b1400362406009106850006390ca83441a1400020432a0d79800005d6d025b3002588025511a94000426040a3ec008420021045b2000006c104983007c884bf0000ff01020d10f300000de040b58c01f520093c42d9000075c1019fb001508007810798000237040df8c02bb2009c040f30000bdc1031b3037b0001a1040c6cc0ca80006841038d302d900016524237000289b4195000289b404f340054301440000b40401e14057c30045080114100f3000144040018c0288000f241057c30060040144000b701037a2003cc002aa1401ed401f1200424400a20003f0104b210021c0003a0402234006c00060010051000a44901cb500f0c80036000a44502a82009bc4001b00134c10c7b500619015bd300063039f014005a003ee340051005ab34003f002b634002d0041f34001b0066d341c0cc00024009e450002100fb8d14a350061900d9530000785e44040006c05ab340005402b6340003c041f3400024066d341cf0c0000300738100002c01c4d00002801c4d0f45502881008cd30000095e44240000700255400005017234000030055340000101a23659508baa812ad800⟩
def w16 : NamedWitness := ⟨.typeQ,0,[1,5,7],[3,3,3,3],198067860,[1259112,1113264,360036,360036,0,0,0,6924,206700,0,0,0,0,0,0,0,0,0,0],unpack 27 337 0 0x2c748000036189b1b700000d8626c310000036189b0a900000d8626c23800006c309b07300001b0c26bd28000036189af2f00000d8626b8f0000036189ae2100000d8626b81800006c309adeb00001b0c268bcc00114ba01a2a20002bf32168a1c000afcc89a15e0002ccb816850c000b32e05a06b000452e8068068000afcc859fff0002bf32167b58000b32e059ebb0002ccb8164dc8000036181935700000d86064990000036189924900000d860648b8001c4868192130007121a0643a800003618190cf00000d86063f700000361818fc100000d8604057e64223e9800064ed858f8b0007121a06639400179a785a7e950000d86269f39400036189a7b380000d86269e620000361895bf9e002bf3205e66a8004adf010a3aa0015f995403ca800afcc950086a00158d6565fe380064ed855b38e40011281428e390059971500f0e4059ec55402139005635957982040bd4ec25a948103eaf2a95b2204011cdc240368102177dd5006e04040a8254006b10355ae95a200000452e8167de000114ba0592d0000b49f6264630001768c859048000b49f6063c10001768c856e1c0000dc8c15ae5000037230554cc00053be01549100014ef80151000006f70e153ef0004147c854e7800053be01534d0004147c85315c0000dc8c14bb50000372305180c00053be00456100014ef801144000053be0044bf0004147c8111b800053be00441d0004147c818988000193b61625b400035d9095c4900025e6c0570b8000979b095b8c0000a359253320000baf0014c5c0005004f053098001c70a012e680000e1690403f066207e24001628b851f6e00097a94247d4c000eedb850004a7081f380002b1ac14014b9e207c740002f16051eb10000730e144020001938c090fed0001a21a043e70000bffd010f8100000d320410080006ae305004adf0c97f20004def016230800311760188bfc008dbe80622f60001e6d8188b9000657360622db0000b9a0102a9f30c6a68c010be0415a949000aac5810668166c4c08c004b5b0952fed0023f38814bf6c01dcdf0052fd2005ad170d4bf24026938804b649000aac5810f3b4008fce2043cdb007737c010f34800a59f6143cc9009a4e2010a38c001a5895423d30002763d503e4c0041cb8540f3900072139501464001c84e5403de000c241f500f0c00aa7cc540306000a7c41500bac007db1454029100071f4d5008b80071a4cd402130005484d500558002bf325400e1000d6a655001f80024b98d40075000d19415a711800126c02622c6004f3ff8988b150035d842622c4806c9e58988b0c00d7e320622c1802a3690101eea30c6a51e017428225a940c003fd2015b21e007f4d0252fc78070f30894bf0f00220e0252fc2406767e894bf060036d46052fc0c07107a812d90300415bc243cc3c008838090f309016c386043cc1800a375890f30301c41ea240f378007e87d500f3600284fbd403ccc0071e33500d9e00f89af5406f16550028f8047ef98900a23001c7d354021d800fdf215006de00e48fa54014580066e4d502d13f940037e00758c40400d8c00d19415001b30034650544b50d05002bf3240006a80212c70d000270084124565f80b01fc4b8597e0200193b6265f806001db68597e010083d962406a9e0225f80200b61f0502a0f7ec04afe3886a502404f3ba956c80902f34f0904a8638c4bf0241e7ba2252fc0501de95094bf00c090e0a152fc0102f34f092d902401a256143cc0902f34f050f3014077a54243cc03024382890f30040bcd3c2423709021c349505102401448d540f309034a88d5010e08001957d40360902a0f7f500d8040027b15407a44cd0070494200288900618c0500a204018d8054021c20015e4750087040063485401b09023d97f501e9133400362405b0862437375e500b5896400063904f25a0d0ce8d414096bee0c0002043fdfbc240634e63000e1f021e600000f2b985015e250c040de3880185fe846a50000b53da0402e6aa30058d04216c800030fd68501b59b8c05f4b70800f5d4844bf0000e6ca60408c1a22001d3b210f300000131a01003f408c0556188801c543842d900009b184041204fe207980000ab828100fbf10c072f1988020c7a840f3000080f2e040a1f94300998ac2032a0001ba6201010b6f0c0b640016740c240a1f94300592f2202370000b32e05065400127f3e2401bb2e50021576300ada3c2014400000a248503be188c06ada48801ba620403cc0006e988040a2000423a8090353358c06540188021ca504014400087294040ba3302003cc002398b0500d89c1401ce3a8800a20003d9e614063fd820021c002e5f605006c000562cb54014400158b2d5029fa614028168880117d8040036000040c20406491a5009f53d2008e62c10006c0010d55c10f30619404ca7310094b948c4d4ed0040018c108200a040576c450005a0022cd58d047f22cc0014402332381408580630003f000e542850521694c000b40109a2214002400012be950571560c0773cd040006c0046ae8040c5a6650002892300012000383b85060552cc0b3a33040002401611c0042b7dd25006e9884046da1230000784d06850105a6ad4c0001b0056c882408c028300005402729d090000f013e6de340316745019245c300002401dcc88900006000df705419245c30183db0200000c013ef18100002805be99341ef27c501bdd52400000908ba5bcd00b2e78800001c05ffe81407a74b3000005017ffa0500000c05be993409fbbb300091e6200000100ddb385df0fcc8889448f0429a1de80⟩
def w17 : NamedWitness := ⟨.typeQ,0,[1,5,9],[3,3,3,3],35184555,[185976,177528,63636,63636,11748,0,0,5184,9240,0,13380,0,0,0,0,0,0,0],unpack 25 441 0 0x14be22c238000f8941403e2504b073000052f810014be22b818000f8941403e2504adeb000052f81a32900045dc85a2f3000279605a2a2000224705a287000224705a1e500045dc85a15e00024cf05a14300024cf05a0a100045dc85a06b000279605a01a0002247059fff0002247059f5d00045dc859ed600024cf059ebb00024cf05977400028cf81975900028cf81973e00012cd81972300012cd8193f90002796019372000068881935700006888192b500011940192640000688819249000068881922e0005065819213000506581917100027960190ea00006888190cf000068881902d0001194018fdc0000688818fc10000688818fa60005065818f8b0005065817599000210d817311000210d81007c4a21a7900000cd21401f128469c900003348138d9000210d813651000210d8100580820b490000311414b424000891c068d580003e25368863000264c3655a80007c4a3663940009ebf9663700001c7d1627400006daa16c9d60007c4a365a76000311436276a000ca8606230f800457535a9aa800cfc935302a80025a4342df90003e253423da800cfc9340f9a80025a43404a6a140129a84003ca8010e4006cee0800966c36a078800404d166424800189f14330380026ee3428e3900c17d3423d3900b59534049b800a6f844036a51000f0e402352050084e401ef891a71200015abcd79820402d654d6a5204030abcd4bf204003468d00e67c50036810278c42401b8100dab254006b1045ed434006b0000f4c34041fb88b1300001a2201afec00034680500e1a222baa00008ed416b590000d1a00688000009b28167de00009b28164b40001bedc0646300013a2824014850800d4d012412000097f8063c100013a2825bd8000021e405b870000dc3e05b36000021e415ae50000dc3e055330000f732054910000f732054400000f732353ef00030c481539e0000f7321534d00030c4834ca8000021e404c570000dc3e04c06000021e414bb50000dc3e046030000f732045610000f732045100000f732144bf00030c482446e0000f7321441d00030c48069fa0000180f169f3400032a91662e00000603066274000209d2626200004c53040072d88003dbc1225b40000c7b056d580001056153320000fd9515324800179df0531700015531053098001e1d115302c000232b24b9a0000672f04b8c8000e379247b30000579c147ac400012961440200012c72043f48001a8bc243e70001840e143d980011efe143d2c000232b2438f400038042433e400016f2242f40000187e042ed4000311424001bc08092d00006888108a60000bfa8906a500008448104020002b5e4503e7000248341037b0001f2fc5034500007cb05030f0000efb8501b00001d52c9017a000298145015f00024834597f200007fe0d97ed8000baa8d97e900021f84d97e480031a40d88c680008610d000d11400161bec88c200003a80588bfc000f47ad001c294222f600073f6b622ed0001d52340353410005ab73222e4000ba9c1622db000999c3404cd2900047c8b222d2001197f140280e0c88b24001546857998c002f994d010dcd41a9a3001e80d356ce3001179c3530230028c9b35301100012e4352fc9000a062343d1100012e4343cc9000a062342dab0001fd434038f5940a38c0058278d002fc45023d3002d2ca341eba00000ae3414a3002604634145b000bd99340f930035361340f5d0007efc340f4b000e30a340f390013470340a3b000bd9934053d0007efc34052b000e30a340519001347034001759401128000e9681006b435000463900017601003c300094ec040369000661214034500047c94403060019b9914022e000d83c0401560019048069c4600249ae240282d8ca7112002c1d89a710c0028578da7106002b9d4d005a663222c60024bd00622c54009ca50400af2100057de3222c4801e76e0622c3c003ecd3622c300124083622c240008d63622c18013e303622c0c001a4c3402ab0507981e0043c7ad0124ef41a9478033be2356c87800d01d352fc78034947352fc240137b8352fc180019edb52fc0c01b867343cc240137b8343cc180010a7343cc0c01b8673428878006f785414478005118240f37800dab2540f30c0029e5340510c0029e53405729b400d9e00259b0100bd6002f1b0900a3e00700ea9008760008b589019ba85001b78003574a401b0c00629a24014580057de2400df801ff788400d8c00a95644006cc00a95644186fa94061bea402efcd0c001aa04b3ea01000bd0001260d000b70018500d0002d0015dd0d00027002d070d000090329c408007f7a169c407005937369c4060033a5369c405001d5234030390ca710100099185a7100c026670d010830329c402006f1e169c40100a062365f808002e41365f806002199365f804007ad0365f80200e688340320890798024053a84d02bbae41a9409037bc334072eb905b2024057bd0d4bf02414f1d8d4bf00401d7fcd0f302401d7fcd0f300401d7fcd001ab850288090105a53428803006cc62402a919408dc24082d28d08dc0400297cd07980c01b318906540400297cd05102404a79cd0078a2500f309030dfe3404a410022d814023959400d824009a805000d802003601001a22140288900aaac1402881001d581401b09000a4a54223e1900018e41c2f60d0018e000c81110018d800ce951001a344000634007be234009fa900018c801cf50d0018c4007078d0016a0007fe11001698005998d001690014780d001688014bd8d08a9ba500008106958234022644c00753011e6000001c92040290acc01af7f20025efc46a50000ae30015b200006579cd020bfe3004e180800412e112fc00023db40403435cc3cc000000cd850187a43003c0c0800535810b640001f5840403ef4cc005ffa207980000d42e0408eb6cc011afc2000faf840f300007ff381018dda300140d080ca80005eef0101f4523000bd7880b6400040f98508dc00070e0cd065400070e0cd02bad0201440000428a040833a0c0270c02003e448403cc0007a20810013f83005c7608007074100a20000f31e040a08ccc00725420055ec040144000a76e810105362003cc00198061400bfa90010d89200288000dab614021c00210f01401b00010d8924014400106501403c6c14007cbf4008b360800360004efa8500e272200724684001b000891b01051936501d974900462cb315ced9040018c09c0678100144002c138d01cbb3300592804000fc0023fdc1000d80003c49103677c30002d000a13a14001b002989e340012000301a340d9df0c000240044d90100021002b948d09500a5005a229007fe3ab0000782841c00400475900001b00b66a0d000150061dd8d0011d6400003c0223ee340c1860c01c5a820000240015ba04004a35400006000798110011d6400da2c8c0000300a23f0100002c02f480d00002800eb48d094f08501d275900000240e0e08d00001c00f930900001402d1a8d00000c00c870d000004034708d000739328cb4ec84f446d90a4b3680⟩
def w18 : NamedWitness := ⟨.typeQ,0,[1,5,11],[3,3,3,3],27670,[192,120,40,40,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 15 412 0 0xb4900001016d1d4000405b34c0001006ccc400040100508b0c4000110401122c2a400050500448b08e000140401112c1cc00050100448ae3c000141401412b88400044100444ae06000140401412b7ac00044100508a32900038168bcc000941a2a200038168a1c000e05a2360001116886c000445a1e50004c168578000e05a14300038168284001305a06b00025068068000e059fff00038167eb80004459f9300011167d740013059ed600038167aec000e0593f900025064dc8000441935700011064ad4000441926400011264924000441922e0005d06484c0017419171000250643a800044190cf000110640b40004418fdc00011063f040004418fa60005d063e2c0017410050875990001105d44800044974f70001125d15400044900508000c473110000e05ca2800044500388726f0000315c73400044964d4000112592e4000449624c000112588c4000449556e0002225554c00088952e600022254b2c0008890050838d90001104e14800044938370001124de540004410050836510001104d72800044535af0001104d434000441281400011249fe4000449258c000112495c400044918ae0002224624c00088916260002204582c000881a218c004b168836000dc5a20b40023167e430012c59f8580037167e0d0008c5956a0000e05d223000301b2758001326c9d3000a09969d2001324011229fa540050100508a7ce5001106276a000941799aa00014402831a9aa8030010a3aa00015404e5023da800a0d00a1400a1000f2a001406cee08004c9b3b8100282697306004c9a5cc140132673c0b005099cf0180142669a0b005099a6818014265fe38009850a38e40285423d390043500a1000f0e4024169c480004c9a711f003c25a94810054d00da0403c540d850006b10320da20000039167de0000e0592d00005f06463000098990480005e063c1000098576f80001405d6d00005056f600002515b8700019096cd80002515ae5000134100f4854cc0000e0549100012c551000004b04008213ef0002f814e780004b0534d0002bc13a380002b24e3d0000ac532a00003c04c57000190130180003c04bb50001901180c0004b0456100012c914400004b244bf0002bc111b80004b2441d0002bc998b8000101662740004098988000100625b40004051f6e00016143be80000490d14000122433e4000e890bb50003a242520000449092d0003a24026201a940005050438000272410740009c904020004c040f9c0009c101b00003b2406540009c9017a0002704057c0009c197f20006f1402c4002c1223080005c10078c6a68c0020040154005a3130230007614bf240013043cc90004c10caec005c042dab0017010a38c0038540143028da00004100c6c08f4c00140405050238b00024108de4003b041eba000545010d4065ac0016341959000ec10516c002304050300f4b00168103ce40115040a3b0008c100294014ac00a03405190045410079400c7000f0c0012940369000e2588b1800850622c480228188b0c00290622c1800ac17981e001ec401831a947805189016300052c017c84bf1e002a852fc2400fc14bf060038252fc0c01a410f309003f043cc18009410f303006904288240005508dde0058d41e6240005505109000124026500f3780098903cc30014340a2240004901443001434036780197500a3e0004a401b7802275006c300145400df800eb50a694075900466c001aa05a9065f80b00a0597e0200262401d225f806002c500a0897e010014165f80200f85016b00190c6a502408c256c80900a0d021500310c4bf02400b94288030005500bb400f0c08dc24033a41e603000550510240143414403000550235403cc24072240f3010050902880c0015405109005090144040142403c500360900511005100050800a224028140285001b090051100362403c140b0501fd400063902c0d00168800b5414a500008103b0d0005000e48798000001140762002d91a940001ca100e8c00e485b200000414014300c4a0025112fc00015210050c3cc000027240263009ca0b6400014e11e600007724029300e3203cc000118100f4c01e080ca80004c040fd202d9000010500f0c00be808dc0005994018300622019500012c10510000af2401750065300e82004d100f300013410288000af24079300ef2004b1005100012c100f30003d2402650012400288001e490087000290403c5001b00013490051000010408a50039400652000d80004850055401448001b0004c04128501d6400b2300063021d01001440007b402530003f001b85000d80001b40af30002d0025c500df40006c00733402b50001200094d0051402b6c010c40002400cc041b4d004c4018cb157f2000078132c1005100001b00b3b4050300042000054012c10000f009fb40b4300002403509000060013540ee30079200000c00dc100002801f34146500e940000090360d00001c02a2403c300000500085006b400000c004b403c3000001005890220c495088094416000⟩
def w19 : NamedWitness := ⟨.typeQ,0,[1,5,13],[3,3,3,3],1953466,[11736,13764,5592,4056,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 20 407 0 0x1644600041406c748000e282d8db8001c505b08e00038a1360e600071426be6c0008280d7a50001c509af2f00038a135c0c00071416b7ac000e280d17980010505a2a200038a0b450e000714168578000e282d0a18001c505a06b00020a0b4034000714167ffc000e282cf6b0001c5059ebb00038a0b2ee8000714065d64000e280c91700038a019213000714031f4c000e28063e2c001c500b4f20001c50969c900038a125a4800071424b424000e282cc72800171015c10c000cf035009000c3f2405762801e5400aec05e663900a1c6ad9c68007ecd1e78d000fd9a1471c8096c34022f2801e1c812d815e6081012f66b5290204d12d4bf20400fd9a04b61400da0414f11200dc0813ec24006b100fd86d898000105090003c257540000fd81a20000020a0a00fd889f7800000f0325a000131406463000183c0c8240004c5018f0400060f02edf000082805d6d00010500b7b000010c856e1c000a140ad9b000043225ae500028502b1fe00010c8561740002190aa9980013320549100026640a8800004cc81072fc627de000123094e780009991a0e5f8c4d3400024612747000082804e3d00010500995000010c81315c000a1402603000043214bb500028500939e00010c89001b06125a0000d681180c0009990a2b08001332145100002664480150204bf0007974288dc0004cc811074001f050b4f9a000741166274000e824c4b68001d0456b2800002592024c086af200014102b6ac00051c1533200021d84a649000714c94c5c0009b10a988200020a053098004cf209734000202892e320009b8823d9800003f24018f1020100007ec143f48002ce2287ce000322810f81000105021ecc0013a1043be80005c44871e800219c900a924067c800007810bb50002b38a165c0002e22424b4000ace484530000b88106a50002b38208700002672410740004ce082010004f74503e70009e70a0360000fd82406540004ce0802761005e8003db0080af8004f3810028864bf90000630597ed8005401a006c0c88c20007da0b117f80006c3622f60024006c45da001200d88b900067b1b1169000cf63622c90027ba6bccc6000decd6a68c005ac1ad4ad80031e35a9490045ba6a6046000decd4bfb4007801a97ed8022fb352fd20005286a5f92010ae8d2d96c0018f1a5b248022dd343ced001e006879b6008becd0f3480014a1a1e648042ba3432bb000f00685b56001e00d0a38c003fd9a11bc800585341959000b0a682946003774d0516c008b39a07ae800d14340f4b0027d8681e7200759cd028ec008b39a029e800d1434052b0027d8680a3200759cd01128007210a0279d405f86200786001fd8100c18011570201488001ce04022e003f900804260022f81006e4008d30200bd0002441401560049e428029a0021c81003840174a02003f0007440400750026e80d388c0044a09a711200405134e20c001ad340415991163000fd20622c54000d86c4589002e14d88b0f003c01b1161800cf63622c1801d466c4581800588d7981e00ef11a10620c6a51e00b7612d4a0601062356c878025b06a5f8f01365cd4bf0f009001a97e1201fdd352fc1800e646a5f8180c0fcd2d903008311a1e61e01200343cc2403fba687983001104d0f3030181f9a1441200300241e6240060048288f000c00d03cde001801a0798600276340510c004ec680951000b08901296000c71201b3c00fd854005c10017ac00dec04028f801ae4480511801800100876002a40200dbc01e9c2401b0c015d848028b0036589005130035f12006fc010162400d8c023880800d9804710108f10a034b040006a80e29a68005b8064d0d0006f003761a0005a0113e340009c05a2c6d3880c00fd89015d8453880800fd85a710080ff6132fc03001fb365f80400ee26cbf00403fd8d7980240b115a0f6c0c019a0435281203e7450394362d90120236894bf02427b0da97e0280576352fc0300dec6a5f80202bb0d2d902404789a1e60480aec343cc0500aec687980601bd8d0f300405761a14401803002423709032c4683cc0600c00905102402389a0798482658340f301004ec680a212009d8d014404013b1a02524002f62404a4600ba8480948800bd89012908018a1202bb1400d82405760a01b0080528240288903730480510202028500870408df0a00d8480dce2400d890219c483bcc5023c4202de08c0018e42c490a0031a001523400632007ec68005a201690d00026406481a0004880c90343eb52800040871883400015000c4680001a00188d017c463cc000034505026466017a6200bd308d4a0002ad8040e2998b640000cf62411e21806f608043b0225f80006fd8100f00600aec20f3000015d8281ae2300c7b1004ae842d90000f7b0204e84c00dec400a50107980001a28081de2301f5310066c040f3000068a0208310c01bd84065400048001049b0600cd8202d900015d82846e0009360d065400126c1a0b298801428202880000fd810547e60339c200a800807980015000406c018062e88028800037b0a0dec0c0219c4018f61005100031ec081fd62003cc002978281c1a2006d70801440002de0407ff10010e001ca814007b2800d80015d8140144002d9c080cf6501cee1005d984003600000f0207120803cf42000d8008e5010aefca02dba405ff1180031837f0604005a0034406800a200ca70d07ef060007e008a005000b4031ba1a00120003f6542f631804f3840006c0108f020009001b203433fd18106984000240108f020004200fd804508828043b100fa9862d4cb20000784e09c08000d80e128d00015010151a0001e02dba342104180001200abc040001800bc4a84636300000c04dc44806f640017b1800005806f6140000a0147c687a095025dd200000483fba3402761000003811e2140000502a546800006028f8d016ec600fd8200000102a602ebd5823c7ed886de400⟩
def w20 : NamedWitness := ⟨.typeQ,0,[1,5,15],[3,3,3,3],3468,[24,30,10,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 341 0 0x145e60003168a8800082d143800105a15e00020b428600041681ac00062d00d0001059fff00020b3dac0004167aec00082c91700020992130004031f4c0008063e2c00100cc7280020579820402dad4a4080b3404a801b408072404a80035880d36880000064cfbc0000c592d00005832318000916412000160c78200024176f800040aeb68000815bd80000a2b70e0003c16cd800028ad728000f258ff0000a2b0ba00014154cc00068aa488000d054400001a0a7de0009894e780006829a68002624e8e0001029c7a00020532a000028a62b8000f24c060000a2976a0003c5273c00028249680005046030001a08ac2000341144000068a25f800262446e0001a4883a00098998b8000293313a0002240091131000041625b400042b5940001494cc8000612984c000424b9a0001848f5880004101a408040001050f9c0002821f020004043be800024867c8000490bb500008a125a0001241a9400020820100004903e700008202f4000114057c00024cbf6c0026588c2000283117f80090622f600220c45da002856a52400e0297f6801c052fdb00560a5fa40020d4bf24023825b24801c043ced00380879b600ac10f32402382195d800b342dab001608023028da00060847160004108de4008020f5d000514196b00020832b2004010516c0040207a58018040f39007e0814760020d014ac00c02028c803f040369001228060c0030100a4400202011700091401b900182802ac003050038400f02003a80070622c600200c4589003c188b0c007031160c00d05e6078018681631a94780524b528d800496a50300802b643c002252fc7806c4a5f87802814bf090109297e0c001a52fc0c062496c8d800412d903008021e61e00a043cc2404248798180c490a21e000aa00940a2090021211b920012401280f3120042419524002a828848014903cde0051207986003240a22400aa80a21800c900f360021201b3c00c5402f5801a48043b00249006de0031200d86003240145800c4801bf001090036300182003660030417a80790001aa0119a0028e002b4002dc028680037805550002d004da0004e031365f8060062cbf008020997e0080b8af300480ab40f1809086a5024014a03ac5b20240312024c078425f81200254bf014021297e01806252fc01014496c81202450f3024050a1e602804243cc0300c487980202890a2028009200940a200c0212067408dc24005211b81801541e60a0024802501e6030084832a060049008a0288060049031a01e61204e903cc0401aa051018052405109006480a20200c9012908011201b04809540360100c4805112020900a204028a010e0807a401b090064801b120105040a01e4016980031c86514003f100568005a2018d000264055a0004880ab41de8000408313406180048798000028a024c034400a11a940002e0820216c800002281030171001c44bf000070203883cc000020a040c03e400510b640002008152079800018081130199002040f30000382040c03640654000281028601d202d900008280f302370003448143005880ca8000a041440003e481530169003c403cc0007820510001f240a980d48016200a20002c101e4007980024500aa00510003c901a400438001c5006c00051200a2000a0404a806080142001b000081008a00a20050800360015042328079005a617b10006303220800d0005a00206828300051002c282330003f00482838301a880016800a040024000ca838301108000d802c04042805cc00c20002400341088604f100009005808415005200003c04534022009cc0001b00312068c00015000820001e024341418070800009002020000c001d415980b080000300082018c00002802120d3404a802030000091d028022000007014280ab0000050142800006020d010600c200000100e2cf520688864c0⟩
def w21 : NamedWitness := ⟨.typeQ,0,[1,7,7],[3,3,3,3],27408,[246,126,42,42,114,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0],unpack 14 189 0 0xa8801509245c000481009112426001501009091f4c001501009091f160015016a6aa00540cbf7f000315a9a3901f8ad4a4083c891e617c00448054892d000060280308006092090000b4175b4000060b7b00000c05b87000180ad9b00003016b94000600a7de000630534d000318271e80000c932a000018298ae0003004c0600006025da8000c0512fc000c60883a0006306262000108312da00084188c2001c22c45ec003905a9a300c30a98118052854bf6c01320879b60003042dab0003ea11e9800a3508e2c0039a832d6001cd403c300206b116300384988b1200f6084f886a51e00900a5f8f00ff252fc240378216c92002b508dc9003fa832a4801fd40f324001aa02892000d500d9e0081a800d5024655a940b0108a01c21a940a0028a0c321a94090948ad4a0300b4900110d4a02007c56a50081024b52802021156c80901b0a97e0580fc54bf02807e4824084bf0242462a5f80c033152fc0401f9297e01027c54bf0040ae296c81602124b640a010925b20480a852d901805a496c80802124b6402040925b200808450f302c07e287981403f143cc0902b8a1e60300cc50f301007e287980409f143cc0102b8a11b830018508dc0c024a8055408dc0800c4832a0c00614195030092a01550195020030a0798480df503cc0c024a81e602004d4051090026a0288180495014404009a8051120035400639103aa001fd000d5000fd801ca8007e800354003f2011aa00169003d500020440ea8000b400b54000560102a0001f005550271004e11a940003782b6400010850661097e00020450439005d10b6400004823cc0000909055901e600021050139016c800324503c1002d10237000060208a200362032a0000c040a840030405100000c0832480678807980019810288000cc483b4801440022228051000575401b000206a006c0025f5001b0000fa8c554031a0003180498d0014402d028005a00ff14001b004faa0095027c60504400024009008c55402ea0126300007848c120003605a090000f01fe480004809f54060a003cc000030486485714051187dd20000093ee8a03920000070180a03c30072400000a04b14018600e4800000c0722818080000040ea28079409018d4a22cb824e6c0⟩
def w22 : NamedWitness := ⟨.typeQ,0,[1,7,9],[3,3,3,3],33654,[196,192,64,64,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 15 427 0 0xb08e0004016c1cc001005ae060004016b7ac00100597740002224002125d64000801973e00002265c8c00008993f90001e0648b80010099213000402645c40007818fa600040263e2c00100575990001e25cc440007890008869e4000201400221a7240008055ab400002256a6400008938d90001e14d944000785008042d24000020402020b4240000811df400002147764000089a34d000041655a800058595658002016639400020589d000020165a76000989690d8000624b13600018989da8001e06230f800811010106a6aa00023428ea80101508f6a000484040500404003ca800641b3b82002016cee0600805a5cc10004169730300105a81e200201664248002050cc0e00041433036003850a38e401e34001b023d39028e5008100126e00071403c3901091a7120002045e6081008116a520404034288810081508de0401e2404050036810080904810001ac412934006b0000910080801584b1300000a06bfb0000e85aea80005c16b590000e8592d000080064630000e8990480005c0402c223c1000038575b40002025bd800007816e1c0008215b3600007816b940005e058ff0000481617400012057bb000048954cc00058154910001609510000058253ef00047054e78000582534d0003e013a380000414e3d000110532a00004204c57000208530180004204bb50002085273c000120492d0000485180c00058245610001605144000058144bf0003e0511b8000581441d0003e01a7e8000111626200004414c260001a047db8000a45007c8100800040043f480011810f9c000280438f4000d89004880bb5000201424b4000c8906a5000322410e0000b89041d0002e241008001d0503e70002e140dec00080503450000e0406c00007090080401950000e0405e8000b89015f0002e040124002032231a00070588c2000083622f600131188b90004e1622db0001450249088b4800221622c900014d01fd00140c6a68c00381401c316ce3001085002100308c4c08c0038152fc90009450f3240025142dab0009010a38c003d540623023d300204108e2c0002142379002781065ac00021419590027810528c005534145b001f9503e4403e4c002c040f5d00200101d8c03d2c002c140f39005785028ec007e04053d002001014ac00a23405190057850141400f0c0062440369000c8500d14002e0404840030600100100bac0034440291000281008b800580402250013810084c000c4401b900028100558006a469c46001a4988b18006905e6078013d1017f001c8c6a51e006c85a940c00b81043904bf1e0001052fc3c00ac94bf0900cc052fc1800dc14bf03014804b640c00b810f30f002b243cc24033010f30301480437b24002950b6490006042d90c008010a21e002a5404dd02377801f2908dc90046242370c00481065490046240f37801c1503cdb0050340f3240109503cc300cc240a224012890145b00620405124015150144300cc0407250036780008900a3e0028240288c0048100876002d0401b6c00391006c300425400d8c01509001b3005404262502d04027930006a81c38100033002654000b401a5100027010c5401240020329c40a00705a71020008369c40600385a7101004e169c40300685a7100805e44008c1e600900ded027b00300c6a502406d956c80902005029b0009ac4bf024139152fc050080d4bf004020143cc09008050f3014020343cc0100805005f40a2024020342880300709007f40180c08dc24080141e6030070905102405dd41440300709035740280c03cc24008240f3010080502880c01c2405109008050144040201404050036090081100d804020240205002040028890080500a20402014021c1004c5006c2404054020500182000d89002050018e8027341b840006390718d0018e00044400636001d10018d0027440063200a8d000fe401634002d9008cd0a094020100002040c034000550044d000054003340000d000cd0091000bcc7980000231401e300802008011a94000270100f8c00f885b200005a1403730076200d7112fc00025813cc000076140373005b200b810b640001c010180801b041e600000a0405f3005520116103cc00014010188c007880b64000fe14062302370002f050018c03004065400058040782007a101440000181009140250c028880418403cc0005e04044200a20002d050208c02788051840144000580404e2003cc001805006540089000a0800a2000601401020021c001f8500dd4006c0004c14014400138101e5400d100240800360004414037500662005a10006c00154104094050500648c0018c1ac2140051000c0d006d40280c00304000fc007e041183003a10002d001d81006d40328c0006c00560400120003150350c04a0400024003004000840128d0b894033900001e0118340d2300006c05b890110c00015006c040bf300003c03d010000c0004540c4300f0200002403e8101d5400006004e4401240110301b8200000c03d010059000002c04d341a050157c01023074c2000009261850078800001c0281406030000050018500000c0333406d30000010030500d4c88b082d9845f7c0⟩
def w23 : NamedWitness := ⟨.typeQ,0,[1,7,11],[3,3,3,3],4310,[34,18,6,6,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 235 0 0x59a6000141b3310002836188000316c2a400062d8470000c5b07300018b5c78000316b88400062d7030000c5adeb00018b27f20003040111245c000c0401112426000c0645c4000608062001891f4c00050401891f16000b05d66400064b9888000c938d900018a6ca2000326c9d6001a4cb4e900081a7e95001934f9ca00326276a00060b53550049108f6a005c211e9c80c1407a0d4a40806a4288810064c9680002419048000482eb68000325bd8000062b70e0002416cd8000192d728000905533000024a92200004951000000929f7800101539e000022a69a00040538f400018a6540000314c57000122980c0000c12ed400048a30180001245610000208a2000004912fc00080a237000012441d000202c4c4000141896d000282011088c200088311720007040220d4d1801104082098118007052fdb0002085b56004850a38c00482056408f4c00742018408e2c004820cb5800f140f4b002c281e7200485014ac00b02028c801214026801e1800a4622c6003c0c45890028102283528f009c9042825f8f002890b6490011211bbc0055423724010a832a48048903cde0041203b400d9e001d217d40be8000d50046d6a502c030ad4a050032402e003886a502413cad4a0300625a94040064b5280404456a5004020a97e05806152fc0a00c4810412fc090522a5f80c01894bf010031203d04bf008028a97e0080a24b640b00c496c81400c92d9024029200d02d901801925b20200324b6402022496c80201090f302c03121e605006143cc09014487980c01890f3010031203d00f3008028a1e60080a242370b004280cd0055011b8480914237060042846e060055006a046e04014906542c008a0ca83001141950200e281e6120ac903cc04010a028848021405101004281d50202003cc0018e42f8a001fb0034403a0001f900614002d2011a8003640171000248016212540188000102024d00017c01ea0002d003d400058002a8075000056004680007c013500009800ea02880182352800030100442d900000c5018401b112fc0000808182004885b200001047980000a281d203cc0001c285b200090908dc000d920ca8001b24144000204827200d0807980009040a20002048262005100048280510001910036000c2a003600010422a81990035625890006302da08007e001c5000b401a0a000d800e5406a80004802f1437a805d005260000f03cc10001b0199202900000f00812031400009016120314056601b200000c014082b501020000048173400a000c800001c048a024c00c400000a02c500c600000602c501e6000002038502e65b52141082400⟩
def w24 : NamedWitness := ⟨.typeQ,0,[1,7,13],[3,3,3,3],1952,[14,12,4,4,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0],unpack 11 346 0 0x2c88c000c1b1d2000216c6dc00085b08e000216c1cc00085af9b000306bd2800085af2f000216b81800085adeb0002165dd000089975900021648b8001410108921300010404223e98000418f8b000505a7900008969c9000214b490000852d09000225704300085969d800226a01200109006c6a6aa00204015028ea8004d009400f2a00206a078800899909100125eaa4a00897aa91001257124a00895c49100124f7a4a00893de91001247e24a00891f891001265fe3400857998e4021428e39008d009400f0e404169c48000897982040234288810095009400da0404240f500440006b101cdb1300003140222baa00004192d0000806463000109004890480007063c10001056e1c000125ae500004954cc00042549100010151000004153ef0003094e7800041534d000305315c000124bb5000049180c00040456100010514400004144bf00030911b800041441d000309898800011625b4000494c2600020401207e24000451f6e0004247ac40004110080003243f48000810f9c0001043e04000810402000324013223080030588bd80101622ed000c588b900080622d2001814bfb4005052fdb004c54bf48008152fc9004cd2d924002043ced001410f36c011143cd2000450f32401314025028e3000ad0516c001040f5d0008103d2c001040f3900285028ec00104053d00081014ac001040519002810112800254035003c30018500c1800614022e00241006e4000840156001850038400584007e00025001d4003869c460008988b1800a0622c54018188b0c00405e6078016d034c6a51e00aa56c87800e94bf1e019252fc3c01a14bf0900f052fc1801694bf03019043cc3c01a10f30900f043cc1801490f303019042887800f503cde006a40f30c0249014430093404a58004900f36002a402500367801c900a2300084021d801c900516003a400d8c00e1001b3003842b500f401730006a818410014700254002dc00cd00033004b4000b404ed0002701fb4023002229c40a0045a710200114013002229c4040085a710080725e6009010d030c01486a50240c14043001216c80901c503ac4bf02415152fc0500654bf00c05152fc01020d0f302408143cc0500650f300c05343cc010205015408dc24052408200f309024501292800a404a48002901291800a404a44002901290800a4036090115005400c800a22402140288100950087080194021c100c5006c240254015000d8900c90018e801b40f500f40006390c0d0018d001b400632002d000b4402340009900cd00024403340008c004900022001242a50084000081030d00005403340000d00cd010c00887980000214043003200c11a94000241014c01885b200004140330072011912fc0001e100483cc0000714043007200a10b640001c1004c02c41e600003040330062013103cc0001c1018c00480b64000d1407302370001c90204065400060406a01440001a502cc01c8048403cc0005040c100a2000041020c010805c4014400060408a003cc001a5005400a2000c240620021c001c500940108006c00021401440020901540408003600051403500c200690006c0012105d402b00acc4dc40018c0a20404300051004c5024c04c4000fc00b0412301510002d001c10009000154025010302010001b0024101d4000480023410b031100009002c10bf403b00001e0143402400cb00006c0649010c00015007240d300003c04010000c0013410b00720000240441003400500000601b240f3026200000c04010090002c00002c03141b5012400e30000092585010800001c021402400000501ad00000c043405b00000101859e682ce43a40⟩
def w25 : NamedWitness := ⟨.typeQ,0,[1,7,15],[3,3,3,3],22040,[254,126,42,42,116,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0],unpack 14 188 0 0x2c44917000540402c44909800540402c447d300054040544005448f8b000560cb4e9000a05a948102792b642c0012992d0000960c8240004b05bd80000182dc380008416cd8000060b5ca00021053ef0002b029a6800158132a000006098ae0002104c0600001825da800084112fc000ac0883a00056062620000f8312da0007c10068911840038c188bd800820c45c8000405a9a3001c0a1e6d8004410b6ac0006081e96002304052b0011831163003c0988b1200cc0c458600040424043528f0064052fc780631297e1202b410b649000e4846e48031541952401892079bc00c0900d9e009ea849d4051a008430006a80c882d4a0500b4909610d4a0481d456a50180604b5280802d25a94020458ad4a00809850009097e05014c54bf02430e4a5f80c03c24016425f808049152fc030050a97e0102c854bf0040d0296c81402d14b64090130a5b20300c092d901005a296c80408b14b64010130a053203cc0a0008a1e60481a050f30180784800480f30100a6287980600a143cc020590a1e60081a0508dc1800a48014808dc080542832a0c0051402aa032a0401a140f30902d2a0798080109014424008480a20200424028890062a010e100545049a807e400063905e9a001fd00045000fd8023a8007e8000d4024a0007e409914002d6001ea00169017950006c8051a8001240245441ea00fd000020407e68000b402ed402aa0000b00142405ea0000ac03e2400042007ea0001f00bd5000098021a8120802408d4a00017015b200004a283dc84bf0000742821c82d90000ca28f3000025141424079800090142d9000721211b800294906540014a482880005c141bc4034c403cc0008a081440005c241a0400a20012614028800180a006c002d09001b0002e287d54079200c9311602000c605a7040051002e8a001f803805000b40466286e0c04208000d802381000480026a804540f6181e31000090016023215012c803e0c0001e0cd808000d816b240003c081120cf5000024020120000c0003501128273200000c01a8211f5002280000120a334006400000e06d1409c6005080000140d0280a8c00000c0b62818cc004900000081cc504e99ad3221942084c0⟩
def w26 : NamedWitness := ⟨.typeQ,0,[1,9,9],[3,3,3,3],60402,[306,384,120,144,0,0,0,0,0,0,24,0,0,0,0,0,0,0],unpack 15 429 0 0xb4900000906d1d4000245b23e0000906c238000485b0730001216bed8000241ae060001206b7ac000481a6a400009069a24000245a32900009168578000485a143000121682840002419ed600012067aec000481977400015065d6400054196300001506585400054193f900015264f78000541922e0002a06484c000a819171000150645580005418fa60002a063e2c000a8175990000915d5f800024573110000905cbd800024569e40000925a72400024168a00000915a21400024138d90000914e2f800024536510000904d8d80002452d240000924b4240002452be00000914af14000241a35600030368d340008ad956a0000c36639400091189d00000c4421b7000525b2758003036c9d30008ad969d8000c36a01200091189da8000c44215b8009c900f2a009044330380070d0a38e4053b423d390114d0126e001c4403c39022b100bae4034c40213900ff10dee0001c34288810124d08de0406ab404ac00071100da04095440290100fd1006e0403546c4c0002a69afec0005106baa0001989ad6400051168800002a65a0bc000511404e227de00006059e3400051164b40003361918c000810641200022818f040008105d6d0000f096f600000925b8700023456cd80000915ae5000234963fc000091585d000024154cc0005a25491000168151000005a253ef00067814e780005a0534d000678138f40003c24ca80000241315c0008d24c0600002412ed40008d049cf000024524b40000924603000168915840005a04510000168912fc0019e0446e000168110740019e1625b40006014c9200055853170000de54c260004994b9a0000b412e3200082844020001d490fd2000ca843e70002b210f66000bea42ed4000605092d0000c14215400116506a50001804180c0007e5052b000062412fc000605046e000212410e0000de9041d0001824100800420103e70008b840ec40008a9039600022940dec001e6900468034500020840c3c00138502a3000602408dc00060501b00006a940654000601017a000e104057c0022e197ed80013b65fa40013ed97e480063465f890009110031088c20000c3622f6000c6d88bb4001234040c222e4000b4d88b6c002a3622d20021d188b24005445a9a300264d4c08c00afb52fc9000f110f324003c342dab0019ed0a38c0038040c63023d30026c508f0400c1b4238b00090d08e080006342379001e6d0668400c1b4196b00090d065640079b414a300178d0516c00a8340f93005aad03e0400a0b40f5d00210d03d2c00cc340f3900516d028ec00ae34056100282d014f4008434052b00330d014640145b40c6400661003c3000e0100dc8003144036900121100d140004c4030600275100bac00dac40291000911008b8007f440225000a110084c00f8c401b900091100558009d44013b003151001f80033469c448004ed00550a710c003ab69c418018cda71030019b400c4222c600030d88b120031c622c3c0048d0103088b0c002d3622c2400a8d009d088b0600603622c0c012716a51e0097b52fc7802bf14bf030031b43cc0c00c6d0b6490067b42887800e010318c08dde0097242376c00b4d08dc9002434237180018d08dc30085b41956c00b4d065490024341950c0216d0511e0073341442402a0d03cde016ab40f36c0030d03ccf0084340f3240330d03cc30151b40a22402b8d0145e000c340516c0030d0144f008434051240330d014430151b40c6400367800e0100d860012440360c0121100beb00244402f5801f9100a3e00a7c40288c009110088b001fc4021d8018110087300284401b7803171006c30024440145801f910037e007344006d8005110b290001aa03fc340051c004110003f0010469c4060036da71014012369c4040126da7100c00f369c402015d1a71004018465f8060036d97e0140124402d425f8040072d97e00c00f365f802015d197e00401845a940904a514bf024169c42880901a6d0a200c018240f3b0237090180507980c018241440901eed05dec03cc24015140f3010048d01442401234051010048d00830002c800d824020140360100e850083000a2240151402881004510087040074401b09003b10f4900018e43f0340063600251006d00018d0016340063200e910016980094402d40005a40010d00168803a440008a0024d00b50000220004340008600e910ef500002043f0340007e0025100c100001f0001340007a00e91010f07980000213406f300ae200ab11a9400043815b20000beb40d23009f2009f112fc00045c13cc000064b40ff300572005710b6400026411e60000beb41473007820063103cc0002401030cc057080b6400033140a8b0078202370001d05028ec0654000de040de201440004205036cc060080600403cc0009904055b007820078100a20000cc104b6c03cc8042c40144000de040992003cc00360500d800053c4099400a8200a81002880000810031001b0801b0400870002d0401fc00e4200e41001b00001410051000a504079c019a2000d800570502f0802f04001b0010a0415f50248403f2300063057c0500a9000168002e34005100200d0360c04984000fc004204002d00780d0006c01683400120003110760c00024006004000840160d057d4092100001e038c340006c0200d0360c01808000150108040003c0780d0000901683400018003110760c0000300600401e400000b013cd0079000002804f3424c50325401b9317a620000095d9c500001c04b240000501a4d00000c02d340000101f4d00610059cca3d48474c4f9c00⟩
def w27 : NamedWitness := ⟨.typeQ,0,[1,9,11],[3,3,3,3],11664,[72,72,24,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 13 339 0 0xc22d240000c140308b47500030100c22d168000c040304b43f000301b0c4000309b0a9000309b08e000305b073000309ae3c000309ae21000309ae06000309adeb000309a329000301a15e000609a143000609a0a10003099ed60006099ebb0006099630000309961500030593f900030193de000301922e0006019213000601917100030191560003018fa60006018f8b0006017599000305757e000305731100030172f600030568a0000309688500030938d900030538be000305365100030536360003052be00003092bc5000309956a0003050a3aa0030100f2a003110063028e3903014078c08f4e4060500f0e404910084e40191006302888101e242378102a3414481008240368101e440290100c4401b8100c44006b101246c4c0001826baa0000c040308a200000905a0bc000601018227de0000c1678d00018064b40003006463000182641200024063c10001825d6d0000c25bd80000c05b870002405b360000c25ae500024258ff0000c1585d0000c055330002425491000240544000024153ef000602539e000242534d0006024e3d0000c04ca80000c04c570002424c060000c04bb500024249cf0000c2492d0000c246030002424561000242451000024244bf000601446e000242441d00060142ed4001094215400062411b800090410e000019410080027040f9c0022840ec4000f240e58000f140dec0009140c3c0019940a8c00079406c0001694065400122405e8002284057c002285a9a30018456ce30018453023001e452fc90018443cc90018442dab00281423d3005414238b001c142379002404196b001c141959002404145b0028140f930010140f5d000d840f4b0058140f3900a8140a3b002814053d000d84052b005804051900a81403de000344061000f0c0090500da40031100c180061100a4400191008b8001910084c00611006e400191005580061188b0c0060988b06003116a51e00c115b21e001914bf1e00c114bf03001910f303001910b6490050d01b3023778024242376c01e2423724008342370c03c241956c01e2419524008241950c03c2414424038240f37805c240f33c030340f324044240f30c084240a224038240513c0302405124044240510c0843403678024440363c001c40360c0064402f5801544028f800944021d8016c4021cc00ac401b78016c40145801e4400df80064415140d840006a806c34002dc002440009c020465f804018265f80200c45a9409036456c80900c452fc0904e442880300c24048c03020237090061423701007b41e60300c241950900c2419501007a41440900c241440300c24048c03cc24198903cc0404ed02880c030901442404e901440404ed018400360900c140360100c140288901e440288100644021c10094401b090184400d8901844151411a40180c0018e425850c040000810c0340007c008440007a008440004500444031000c31e600000c24030c048200f046a50000601018316c80003c24060c054200c044bf0000c0100c30f300002424060c0542009042d90000601018307980003c24060c0782009040f300006010123015080b64000a8501530150808dc0000c5022b006680654000c0103c201440002414090c07c20110403cc0009010288001809028b01e0803c100510002b8404300122003cc001514085001820028800061409080087000601001c00908006c00084500f20014400151406d003c2000d80036140490024200484001b000a81090502d1008430006305ac04005a00084400510036340c0c000fc00f05000d800511048301b04000b40150104830001b00600409140004801b05054302a04000240150106050181009c30000784c8240006c012340c0c0302000054030041bcc012200003c02404168c0000900609000060018d05a301808000030030100c400000a01234211406c401e0c000024f90500001c0609000014090d00000c048d01e3003080000040305024329708768119200⟩
def w28 : NamedWitness := ⟨.typeQ,0,[1,9,13],[3,3,3,3],137343,[888,972,324,324,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 16 409 0 0x2884b23e0003c0364460007806c748000f04d8db8001e0901444587d0001e01b08e0003c0b60e60007824051115f6c0007806be6c000f00d7a50001e09af2f0003c0202888ae720003c0b5c0c0007826b7ac000f04d3520001e09a6890003c1342bc000f026850c001e04cf6b0003c099ebb00078132ee800078065d64000f00cb180001e0196150003c0327bc000780648b8001e00c9098003c0191560003c031f4c000f0063e2c001e00babf0001e0972f60003c12d3c80007815a724000f02b4500001e0568850003c0a717c0007824d8d8000f0496920001e052d090003c0a57c00007814af14000f02d1ab000138d89d00006603500900051262329000a26851d500288d00f2a004a0209484800195e663901446851c720192d0126e00070a00f7000f0e40a20a1444080c9342378101bc681e7020054d023a8006d02074c900a4040491200dc0810c24006b103ba6d8980001e09aea80003c1201388a200000a20b41780011a040a2093ef00004e0678d0002340c9680006481918c0008d0b209000192063c10002340bada00028856f600003c12dc38001bc05b360000f04b5ca0006f0163fc0003c02c2e800078155330003240a92200064815100000c90a124844fbc00015029cf0001923534d00097849c7a000288d32a00003c0a62b8001bc14c060000f02976a0006f09273c0003c0a4968000782460300032428ac200064851440000c90a0fd8c12fc000630a2370001923441d0009784a6640004d494c92000d69298b80019805309800384297340002dc92e32000978a20100016e24015101fa4001bc1400a901f38001bc143d98003f60871e80027c90cf90004f8a176a0009f2424b40013e4842a8000a8906a50004f8a08700009f2410740013e28201000aa4503e7000de1206f600078240c3c000f0081518001e0901b0000a212032a0009f0405e8005ac280af8006f0500a864bf9000438597ed8008d1b2fd200066365f9200144680543223080021c0c45ec00468d88b9000331b1169000a235e663000f06b534600330d6a524007c9a97f68008d352fdb003846a5f9200c6cd2d924007c9a1e768008d343cdb0038468799200c6cd0b6ac005b9a1471800a23423c10016268471600144d08de400ca9a0cd0800b134196b000a26832b2005f4d0528c00511a0a2d80195340f5d00288681e9600798d03ce401bd9a051d8019534053d002b8680a56007f8d0146401bd9a01e1803cc1403690005428060c008401008b8015e2203d040084c00640200dc801444401560042028029a001b8100384012f02003f00034140075002340d388c002889a711200151201510a710c003c134e20c00f62622c6000a26c458900054d88b0c005b9b1161200513622c1801986c458180144d6a51e01069a97e3c01f8352fc0c014468798180288d0b64900331a1443c01e6342377807746846ed801f8d08dc300ca9a0cab6007e341950c029468288f00984d0510900a21a079bc045c340f33c0288681e6480654d03cc301bd9a051120144340513c031e680a2480780d0144301bd9a0252c01bc240367804bc4806c180510903784005eb00510100a23005102010ec018624021cc021c08036f002889006c300510200a2c02284400d8c0054083a2503152000354046034002dc01cc680037806f8d0002701571b4e203002a2402a214e20200782403c214e201007e265f806002a6cbf00802dcd97e00c01e1b2fc0100cc35a940907446ad90120288d4bf0241ef1a97e008051343cc0900a268798020144d0dec18015121bd81002a2428809023768288302370901e64846e020036d0510240b65a0f30c03cc240139207980805eb40510900bd680a202017ad0129200071202523000e2404a44001c480948400389010e040350a01b0481441403601014428051120510900a20405122010e0809e1401b0901444801b120288909cca046b406d5d80031c8aa11400634001c6800c6400a8d0016900221a002d1006034002d1006c680013201b0d0002440361a00490000228003120004400664403c20000430006244a7200004088f0340007e002a88000f801e8d0001e80441a0330c004843cc0000288501986016e2016b08d4a0002d6040f318b640000782413c98064880414225f800082813cc0000979a07ecc01a44020a10b640003c0081fb3079800009c482b23010b10078040f300009f020840c03b4405b20005d05042060114202370000a828210301950002d00823420144000510282af301e6100ca8403cc0008d020468c028840144000510506a8602fa2014a08028800138041801001e6000a214051200c00800a2000510a0178801b020043800728103784003600051050051000de0201e1008dc4001b000c00504a8401e610006c004d0086cc501952032a0c0018c235bc2002d0007c340051006a86835430003f00b5828005a01ac8d0009000780a1770c079820003600b40102886000240064850060806b2302ac080004802d0041f828237100d9860000f0adb890001b006d1a0ca8c000150051020001e04da3400024072c6802a300001800484809640237180078800003004e020289000002c0071a01e100000280811a193940f2a8044430000095d54280302000007027c2802a4000005026c680000602c0d00ea800000204e8d028867cc9a29c70931580⟩
def w29 : NamedWitness := ⟨.typeQ,0,[1,9,15],[3,3,3,3],736,[6,6,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 303 0 0x2857800226850c002267b58002267aec0022658c0001165854001164f780010648b800206484c002064558001063e98002063e2c00205d5f800125cbd800125a28000125a21400124e2f800124d8d800124af8000124af140012655a800116274000104288810134237810134036810244090001ac410d032288000011682f0002067de00032678d0002064b40004064630002064120003063c1000215d6d000115bd8000105b87000325b36000105ae50003158ff00010585d0001055330003254910003054400003253ef00082539e00032534d000804e3d000124ca8000104c57000304c06000104bb50003149cf00010492d0001146030003045610003045100003244bf00082446e00032441d000805332000124b9a0001244020001241008002140f9c002140dec001240c3c0011406c00011405e800224057c002165fc8004162308004052fed001052fdb004052fc9009043ced001043cdb004443cc9009042dab00414238b00304237900304196b00314195900304145b004140f81001140f4b0081404403ce40341028ec0105015840041014ac020501464038d00c1800b1008b80125006e401050055800a50038400c1001f80031001d4008188b0c008988b09004d88b0600d188b03004d01400cc6a51e00c906312fc7801252fc0c02343cc0c02342d924010428878013410c08dde008908dc3014906543014905109010d03cde020903ccf014903cc9014903cc302c90288901010144f01410144901410144302c90129600a902400367803240360c01a402f5805a40288c0084021d80204021cc008401b0c00840145804a41d4084018c001aa06c1000ff0151000b702310006f01ed00042006d00033004d00027032d97e0180d197e01008997e00c04d97e0080896a502418d4bf02420d4bf00404d0f30240490f300404d0a202404d0a200c04508dc241c907980c045065424049012014409011414403011414c04200f30902140f30101240a2030114051090124051010124043810194036090144036010114028890124028810114021c102941d40640006390934002d1014400099033400091033439000020438d0001f00510001e8051014004c79800008901301080511a9400040404c03216c80003040cc06201044bf0001013cc00010903300c80410b6400040404c05207980001140cc07201040f30000c103302080b640004503302370006240cc012004406540010106201440002140cc0b2014403cc000c106200a200021410c0a201440144000c100f30018901400288006a40680190021c0020401b0005a4014400324050082000d8004941280210006c00484354064024c0018c10410016800310430005100d140ec000fc03c509b0204000b4028101500024002341ec0f10001b00c0404c101000120020426c1a10000900c041d4094030c6420000783b040006c01b418c02200005402041ec06200003c02041cc0000900c100006002d07b01c800003008101400000a02341940a400000906340000702140000503340000301b406c00000410902b27c8ce107c0⟩
def w30 : NamedWitness := ⟨.typeQ,0,[1,11,11],[3,3,3,3],160440,[1410,816,324,246,672,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 17 240 0 0x2cd30000ae06ccc4000ae06c3100007b26c2a40007b16c2380007b26c1cc0007b26b8f00007b16b8840007b16b8180007b16b7ac0007b269070000ae069004000ae0686500007b1685e40007b2685780007b16850c0007b167c300007b267bc40007b267b580007b267aec0007b164fe40007b064f780007b0648b80024606484c002460645c40007b0645580007b163e9800246063e2c0024605d6640007b15d5f80007b25cc440007b25cbd80007b14e3640007b24e2f80007b14d9440007b14d8d80007b268d58001fe14027049570c000e4195658001685b2758007f89005a225a778007b065a748005a2432df8007b1423d3900601437b5c007b242378104a7264b400014a064120001c805d6d00007b15bd800005405b8700014a05b3600005405ae500014a153ef00028e1534d00028814e3d00007b04ca800005404c5700014a14c0600005404bb500014a244bf0002880441d000288262620000ae0625b4000ae040300488c2000a38188b900034914c08c002f510b6ac0006450a38c01298508f4c015585065ac00b7050656400a30103d2c00100103ce400b481014ac0010050146400b48100f0c006c7100c02222c60028e0622c54003ac622c3000d2452fc78018dc42d92401642428878035b242377808852423724014b24195240427240f324018b040f30c00460405124018b040510c0046040367801b1c4006a802eb45a940b010e15a940a010e15a940902194401ed06a5018006056a501000d9100b141a940201c525a940100bbc52fc0b010e152fc0a010e152fc09015dc52fc0600874400d904bf010028894bf008079314bf004057712d902c043852d9028043852d902402ef1007b40b6406001814b640400364402c502d9008071492d900402ef10f302c043850f3028043850f3024057710f3018021d10036403cc0400a2243cc0201e4c43cc01015dc42370b0033142370a0033240354808dc241470508dc1800cc908dc0c03d8508dc0804a4506542c00cc506542800cc506541800cc906540c02b8506540804a49051024015050666200f3090204140f30300cf140f30100541405109000c1405103003f1405101000c14028890013c4021c2003dc401442007b14006390c8444003fa007b44003f6007b44003f4000f44003f2015744002d9000344002d2011244002d1000344001b200dc440009200e644000810c84440005f007b440005a007b4400058000f4400056015744000450003440003e0112440003d0003440002600dc440000e00e24406488020711a940002bb0401f900042216c80000421400190030c212fc000522140cf082d90000c6051e60000600502a0203cc00059a142d90005eb2423700047a1419500047a14144000261241180805ab100f3000225040a2000261141d7880144001348500a200089b1006c00061310036000ead1001b0000fd107ef5052950057630689440018c0c18c1000fc002c11000b400e3110006c0165050225501a4cc00024015c05077a504d690057630000783063040005400b0440003c038c44000240594240000c0e282417c500000240f78d0048400378800001c03785004840084cc0105200000501051401210017130018c800000c018c5028e3005dc800000405ac506d832a93088bd11041040⟩
def w31 : NamedWitness := ⟨.typeQ,0,[1,11,13],[3,3,3,3],10912,[66,48,18,22,16,0,0,0,0,0,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 13 387 0 0x2584b00075e582700074e57df00075e57bb00074da31000073cb01000073cafe30005ce4adb80073e4ad880073e40bb80073e40b880073ddb7700074da80200094ce87700073cb5020003cdea9b40083cf79b40083ec6dc00015ebcbc00015e7c3000015e7bc400015e8d5800055e8d34002d4e559600165e375a000c5e3736000c5e2d3a000c5e2d16000c5d9a3400104ca73400104c6a7400054e634300015ebaa780085e5a7780035da436000a4cb136000a4ea012000e5ea00f00043e2769400e5e23290001decee060085e973080104e973040104e5fe380085e5fe340085e9c4800085c37b800104e22f600245e9c460005de9c4080085e9c4040195e9c40201c5c0008a00c1c000880191c02c800412c8f8000706c88c000c06c748000b26c6dc000a2402c8b0fa0002c5b08e0002c9b0730002c500b22bed8000b06be6c000c06bd28000b26bcbc000a2402c8ae720002c5ae060002c9adeb0002c900b129a90000b04010800b129a2400070402c4a66e0002c10012002c4a653000281a41c000141a401000141a1940000c9a1790000c9a15e0000c9a1430000c99f0c0000899ef10000899ed60000c59ebb0000c997740004819759000481973e000381972300038193de000281929a000181922e0007019213000701915600028190120001818fa60007018f8b000701757e0000c972f60000c969e40002c569c90002c538be0000c936360000c9005a0b490000594b424000b168d580011168d34000d168d2b000616324a0001163226000116282a00011628060001155d7400051402c498d0c0028198c7c000c500b1262d7000b0662b3000316274000110627370001062683000d062617000c062587000306251b00030402c8b131e00201b131200201aea9e002c9aea9200209969d800841969d5001c1969d20064188ca40088188ca10004100ab028ea801204003000f2a00281b3b814020597f8d0020d5b38d0020d1e78d002050cc0d802050cc0d402050a38e401e50114003c390221437b7c0102401ac0a22040c4908de040169012400368100f240970001ac40c4d001ac0010db130000409aea800034992d0000ac1918c0007419048000a018f040007418dc00002c18b380002c175b40001016e1c0003416b9400034154cc000101524400010151000001014fbc000ac54e780001014d34000ac138f4000101315c0003412ed4000341180c0001011584000101144000010112fc000ac111b80001011074000ac18988000381896d00038189010001c10e3d0003050bd00007c10bb50003490b9a000041092d00018906a50001890402000401037b0004c501b000030988c20017c188bfc00a0188bd800f8188bb40108188b90015c188b6c0084188b480194188b2400bc16a68c003114bf6c004114bf48000914bf2400a510f36c004110f348000910f32400a510b6ac0074100a3028e3000f1423c100103419a1001004145b001b040f5d0014140f4b0029040f390034040a3b001b04053d001404052b00290405190034040195000c869c460008a4039088b1800be188b15008c188b12009c188b0c00c0188b090014188b06003410b649009010a21e0056d02b302377800ba42376c014241956c014040f36c022240f324023040f30c044040516c0220405124023040510c0440403678035a40366c00a2425d407cc0140c001aa07401a710280409a710200211a7101c01c9a710180409a7100c03c5a710080091a71004030597e020020597e01000850dec0401090ca80c01450a202401ed0a200c020501f302370901ca41e603008240f30906b94041000d824008500a22402490625018f00018e4534d0018e001110018d0022d0002300211000228009100240000860152419d414ac0000810543400d000231e600000b24008c00a2005846a500011c1019316c8000121408cc0162005844bf0000d413cc000040d02330b640004604098c1e600001410233007840f300010c102b3000480b6400138501330048808dc00098506540012c1010201440003214064c02f20108403cc000fc1028800108502530028803f100510005b04082800f30000e5029200288002094021c0012040bc8006c00022501c4011c800360007a5001b001281069500d9007b30006305a0140b2c001440138501d301c84000fc008c106030002d005014118c05f10001b006d04074c00048001c507e300c040002401b41074503270051b000078475040006c028b405ac00015007c900012000cd04ab00003c042240cac0000900a8900e4000018016b40b54054300000c045240854096c018cc0000251449000014004d00000400cd037b1ee08805119600⟩
def w32 : NamedWitness := ⟨.typeQ,0,[1,11,15],[3,3,3,3],3944,[42,24,8,8,20,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 200 0 0xa41c00028b4802000516865000064d0bc8000c9a15e00019342860003267c3000064cf788000c99ed60001933d760003264f7800060c917000401921300080322ac0003063e9800200c7c5800401757e000192e5ec000324e2f8000649b1b0000c9a35cc0030b46ac000f16559600040cc63e000c598acc0018b13a000030402112d3bc002065a7480040c9680002819048000702eb68000415bd8000060b70e0002c16cd8000182d728000b053ef000280a69a00050138f40002026540000304c57000164980c0000c12ed400058225f800142441d000284c4c4000141896d000293118400230622f6000e0b5346003050b6ac00b8a11c5801214196b0024281e960070503ce40050a0295801c14051900142807400611116300060622c30012885b248014908dde001120799200a240f30c042480a2480289014430109201b3c00d4415280a900306000d5013816a50280392d4a0481925a940600e2b5280800c500a835280404496a5004040a97e05007252fc090208a5f80c01c94bf010039205504bf008028a97e0081014b640a00e296c81202112d901803925b20200314b640202c296c80202110f302803921e604810143cc0600e487980801c50f30080d121e600810442370a002482420237090082846e0c004908dc08048a0ca8500114195060022832a04024503cc241b92079808041405109008480a2020109008708010a07140308000c72090d000fe8041a001fb004440520001f900f34002d201f880a40001b20022800124021104aa05d40000810286804400005a01448000b0015101480000ac044d00010801220001f00dc400026013880001c019101e400d11a94000220804416c800006282c212fc0001a281020b640003a28f300001c503e407980006850b6400179211b800232419500046282880005050664021100f30001608144000505048400a2000ec500a200040a006c001f24006c0004885a501620090c0018c080820028801a14003f005e28005a01a85014a04c301288000d800b0400120006886030000900c2283d503c20074c35240000f0520100015006120001e047240002404e6801500000c0c24828400000903a6804200000701e280e3004100000280d140418028800000c028a050c01a4000002018503a630a226d881180⟩
def w33 : NamedWitness := ⟨.typeQ,0,[1,13,13],[3,3,3,3],6636,[48,54,18,18,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 384 0 0x2c88c000c2d8e9000189b1b7000313611c000614019160e6000316be6c000c4d7a5000185af2f00031200c8ae0600018b5bd60006268bcc000c2803228a8800062d143800185a15e000313428600062681ac000c280322806800062803227ffc00062cf6b0001859ebb00030b2ee80006065d64000c0cb180001819615000303245c000c06484c00180c7d30003018f8b000602d3c8000625a724000c2b450000185006434428000c52d240003125a12000614af80000c280320af1400062cc728001850aa4c0018b5009000625e66390126851c72024d798204049a1444080934036810484d898000189aea800031344000006167de0000c2c968000541918c00078320900015063c10001e0bada0002416f60000302dc38001805b360000c0b5ca00060163fc000302c2e80006055330002a0a9220005415100000a9a0e4c4fbc0004929cf00015041c989a68000914e3d0001209950000181315c000c026030000604bb5000300939e00018924b400030a30180015045610002a48a200005490064097e000fc111b8000a9220e80042069f3400062cc4e8000c9896d00018202484cc800048a99240018253170001b4a6130006612e320003020248100800048a1fa40018243e70001b487b30006610e3d00019219f20003242ed40006284968000c506a50001920870000314107400062820100060503e7000c02036000121406540006480bd0009c5015f000c032fe40009165fb600122c46100060588bd80061b11768001b622e400186c45a4001ed7998c0031ad4d1800c35a95b00036b5292003cd4bfb40049a97ed801fb52fc9005a696cb60006d2d9240079a1e768009343cdb003f68799200b4d0b6ac0055a147180093423c100156847160012d08de400b5a0cd0800ab4196b00096832b2005ad0528c0061a0a2d8016b40f5d0024681e96006cd03ce4018da051d8016b4053d0024680a56006cd01464018da0237000114044a002828078600e8500da40018a01950004140306005228045c007c50084c0038a00dc8012140156004a28029a004010038401402003a800f069c4600244d38890054988b1801083116240123622c300186c45830030d7981e0061ad4a3c00c35a940c0126a5f87801ed4bf0900f1a97e0602734b640c012687987801ed0f30900f1a1e606027342d92401568510f0024d08ddb0031a11b92004b42370c01b6832ad8018d065490025a0ca8600db414478012682884805ad03ccf0091a0799201b340f30c051681444805ad0144f0091a0289201b340510c05168095100089012960081201b3c00e240360c0064805eb008090087600d8200d860162401458040480289802c900363014120036600f0412280035402444002dc0366800378080d0003300b9a0005a01b340009c0a06d3880c00c900c45388080185a7100807932fc030031403112fc02006165f80201e2bcc012012d6a50241e1ab640480db52fc090756a5f806012d4bf004049a5b204806343cc090126879806012d0f3004049a1bd830032437b02006486540c00c50ca808018a1440480934237090486828812036d03cc24181a07980804b405109009680a202012d00d824049201b00809240288901248051020249008704080a115408a80a230006390c02800c68008d0018c8021a002d300614005a40182800b440485000264041a00048808340008a00c880011003090002180912115408a800010233cd0001f0011a0003d0043400015010680001a020d012600321e6000018280f300c1005446a50001802060c5b2000060a09cc0304015112fc000360804b006107980000c140a98060802a216c800090103360f3000024504e601e2009081e600018040f1806c80b6400090a078c08dc00090a078c065400090209080510000f0a084c06c4036100f30001e080f300910051000121418180b48036200a200054102c400798007450384005100074502c40043800505006400360009050051000c0a0e080036001a0a07480322000d8009c10baa02d405c18003183150400510060684230003f003028005a017cd000900060a188c018200036009010004800c9a190c09c200012006c10c0a02d40461854080001e19e0200036030341e9803080001500d820001e05f3400030008686130079000012024040001803268683021100000601b0404a000c800002c048a0250012400001400c50c0a05d400000906668032000007024280000a04cd00000c051a030c01e400000203c501e65ee2372084500⟩
def w34 : NamedWitness := ⟨.typeQ,0,[1,13,15],[3,3,3,3],638,[6,6,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 290 0 0xa2f300049a2a200049a28700049a15e00049a14300049a06b00041a01a000499fff000499ed6000499ebb00049963000049961500049922e000819213000818fa6000818f8b0008168a0000496885000492be0000492bc500049956a0004198e50004579820404d0a220404d00da040890150006b101468800001167de0001164b40003064630002064120003063c1000205d6d000105bd8000105b87000305b36000105ae50003058ff00010585d0001055330003054910003054400003053ef00080539e00030534d000804e3d000104ca8000104c57000304c06000104bb50003049cf00010492d0001046030003045610003045100003244bf00080446e00030441d0008053320001144020001241008001040f9c0020406c00012405e800204057c002065fc80021623080040622ff002052fed004052fdb009052fc9009043ced004043cdb009043cc9009042dab00304238b00204237900304196b00214195900304145b003140f81001140f4b007140f3900e140a3b00314056100104052b00714051900e04044a00094022e0040401b90020401560021400e10028400750020622c60042404c88b12014188b0c004188b0600816a50300814bf0901014bf0302412d90300810f30901090f30302490b64900810a21e004d08dc9004908dc3014906549004906543014905109014903ccf014103cc9018903cc302cd0288901490144f01490144901890144302cd0129600e900d9e010900bd60169008760109006c30081005160109005130081003630081001b3008105500d0001aa0481000b7018d0006f028d00033008d0002d018d0002704cd97e01004997e0080450631a940906256c80902352fc090d252fc0102243cc0902143cc0102242880301142370906241e60301141950901141440901241440301140f3090a240f30101240a2030114051090114051010124036010114028810124021c103140144100941d40640006390934005a40114005a20114002d101340009903340009103341d407400008116340001501340000d013404c0221e6000011404c06200846a500014101300c85b20000c5033024801112fc000404f3000042408c0820b6400040404c05207980001140cc07200c40f300010103302080b640004507202370002140cc012004406540010107201440001140cc0a2018403cc000c106200a200021410c0a201440144000c103a003cc002940c800a2000c500a00e400870004102a001b0001940144003241280036001e501a0124001b001410d501900930006303b041ec00144018504b0003f00d1432c0210002d00a040024005142ac0910001b00c0402c0004804c50cb050400024030109501101230e480001e110104b00006c06241cc062000054050426c08200003c050400030022426c0e2000024060400018092426c16200000c05040500000280490b5025000002414d00001c0850000140cd00000c06d013010800000404501324c8b4105c0⟩
def w35 : NamedWitness := ⟨.typeQ,0,[1,15,15],[3,3,3,3],377615,[5778,3319,1078,1078,2639,0,0,0,208,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 18 171 0 0x1245c00225a1921300112d0c7d300089684043640086c48f8b0008c10cab2c00089965a7480044d20283200506249680000ec064120002f902dec00001d896e1c00080d2b66c00007625ae5000203529f7800258414d340012c24995000007614c570002034a60300001d892ed400080d4897e0009611441d0004b08b131000078a1896d0003c50c46100135b9622f6002060297ed80027610f36c0013b085b56001cf940f4b002724a079c8039b61014ac009c9280a3200e6d9622c6009adc3116240212a14bf03003390879818019c842d92400e7d20799201392901449009c948712e86a502419332b5280c03419400214352808024e15a9402060b12d4a00813f854bf02449002a5f80c0411952fc0402d8d297e018047294bf0081ed22a5f8020ad424b6409027f0a5b20300d0692d901004bd496c8040c1614b6401027f0a1e60482b5050f30180823287980805b1943cc03008e4a1e60103da490f300415a8284e16808dc24034b2846e04042d9419506003b920ca81801fe9065408095a481e6121d67940f30100bd8a02884805ec501440402f6280511200a594021c6010d92010e1010d89001b080436483b9f40666600031c84dcad000fd810c568007e8041914003f20bc40a0016b000611000b4823812800364053d14000920387aa0ee7d0199980001021372b40005a0224da058a500005606f292000210006090000f82381480004c0dbca40000e0387aa079c200cc723528000a3b056c800021f4a0808212fc000b75ca0c6c20b640005e74a3cc00010fa50755d01e6000412050b64002ec34846e001110a41950008884a0a2000252690ab650156c900f3000310c2051000252650fda10028800451a506b7500144000e885006c0018e5480384800360039442800d8002d19455c5a05c6f00a2158003181efda10014401df128007e0198914002d01d134a2ad030244520003600b0e040012002650a349fb00009019ff4a2c1b502e3780510ac0001e0f7ed08000d80ef8a4000540cc4920001e0e89a922b9100001200a3a1000060099448a0cec00003080d54866b140ae5a00000483d06d001558076f200000701ab0a007fc014e86011a0800001408d028122cc00000c10ff2832e6c024950000008124a50d58d97627a2eec020a3680⟩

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

theorem leaf_shape : (leafWitnesses.all fun q => decide (q.kind = .typeQ) && (q.special == 0) &&
    (q.floors == [3, 3, 3, 3])) = true := by decide +kernel

theorem leaf_names : leafWitnesses.map (fun q => q.names) =
    [[1,1,1],[1,1,3],[1,1,5],[1,1,7],[1,1,9],[1,1,11],[1,1,13],[1,1,15],[1,3,3],[1,3,5],[1,3,7],[1,3,9],[1,3,11],[1,3,13],[1,3,15],[1,5,5],[1,5,7],[1,5,9],[1,5,11],[1,5,13],[1,5,15],[1,7,7],[1,7,9],[1,7,11],[1,7,13],[1,7,15],[1,9,9],[1,9,11],[1,9,13],[1,9,15],[1,11,11],[1,11,13],[1,11,15],[1,13,13],[1,13,15],[1,15,15]] := by rfl

set_option synthInstance.maxSize 100000 in
theorem leaf_cover : ∀ a < 16, Nat.testBit a 0 = true → ∀ b < 16, Nat.testBit b 0 = true → ∀ c < 16, Nat.testBit c 0 = true → a ≤ b → b ≤ c → a = 1 → 
    [a, b, c] ∈ ([[1,1,1],[1,1,3],[1,1,5],[1,1,7],[1,1,9],[1,1,11],[1,1,13],[1,1,15],[1,3,3],[1,3,5],[1,3,7],[1,3,9],[1,3,11],[1,3,13],[1,3,15],[1,5,5],[1,5,7],[1,5,9],[1,5,11],[1,5,13],[1,5,15],[1,7,7],[1,7,9],[1,7,11],[1,7,13],[1,7,15],[1,9,9],[1,9,11],[1,9,13],[1,9,15],[1,11,11],[1,11,13],[1,11,15],[1,13,13],[1,13,15],[1,15,15]] : List (List ℕ)) := by decide +kernel

theorem leaf_edges : ∀ x y : Fin 5, (y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)) =
    (Kernel.edgesOf .typeQ).contains (x.1, y.1) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem leaf_main : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
  unfold OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H1_R1.H1
  intro b e5 cs hcs hmono hsh cE okP
  let cN : ℕ → ℕ := fun a => cs ↑a
  have hcN : ∀ a : Fin 3, cN a.1 = cs a := fun a => congrArg cs (Fin.ext (Nat.mod_eq_of_lt a.2))
  have hmem := leaf_cover (cs 0) (hcs 0).1 (hcs 0).2 (cs 1) (hcs 1).1 (hcs 1).2 (cs 2) (hcs 2).1 (hcs 2).2 (hmono (by decide : (0 : Fin 3) ≤ 1)) (hmono (by decide : (1 : Fin 3) ≤ 2)) hsh
  rw [← leaf_names, List.mem_map] at hmem
  obtain ⟨q, hq, hnm⟩ := hmem
  have hsh' := List.all_eq_true.1 leaf_shape q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsh'
  obtain ⟨⟨hK, hS⟩, hF⟩ := hsh'
  have C : Ctx 3 0 q cN := by
    refine ⟨by decide, by decide, by rw [hnm]; rfl, hS, ?_, fun a _ => (hcs (Fin.ofNat 3 a)).1⟩
    rw [hnm]
    intro a ha
    interval_cases a <;> rfl
  have he : ∀ x y : Fin 5, e5 x y = (Kernel.edgesOf q.kind).contains (x.1, y.1) := by
    rw [hK]; exact leaf_edges
  have hfl : ∀ r < 4, q.floors[r]?.getD 0 = (fun r : ℕ => 3) r := by rw [hF]; decide
  have hok (j : Fin 7) (r : Fin 5) : okN 3 0 cN j.1 r.1 ↔ okP j r := by
    unfold okP okN cN b
    split_ifs <;> simp
  refine ⟨wF 3 0 q cN, ?_, ?_, ?_⟩
  · intro x y h
    have h : (Kernel.edgesOf q.kind).contains (x.1, y.1) = false := by rw [← he]; simpa using h
    unfold wF; rw [if_pos y.2, h]; rfl
  · intro r j h
    unfold wF
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    rw [if_neg (fun a => h ((hok j r).1 a))]
  · intro X hsupp h0 T0 T2
    have hX : ∀ u, X u ≠ 0 → Val 0 u := fun u hu => val_of (fun h => hu (hsupp u h)) (by decide) (by decide)
    have hd : ∀ (u : Fin 7 → Fin 20) (j : Fin 7), dd (k := 3) 0 cN (fun r : ℕ => 3) u j =
        if j.1 < 3 then 1 else 3 -
          #{a | b (cs a) (j.1 - 3)} - #{m : Fin 7 | 3 ≤ m.1 ∧ u m ≠ 0} := by
      intro u j; unfold dd; simp only [hcN]; rfl
    have T0' : ∀ (u : Fin 7 → Fin 20) (j : Fin 7), j.1 ≠ 3 + 0 → u j = 0 → #{i | u i ≠ 0} < 4 →
        0 < dd (k := 3) 0 cN (fun r : ℕ => 3) u j → dd (k := 3) 0 cN (fun r : ℕ => 3) u j * X u ≤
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

theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H1_R1.H1 := OMA.NB.leaf_main
