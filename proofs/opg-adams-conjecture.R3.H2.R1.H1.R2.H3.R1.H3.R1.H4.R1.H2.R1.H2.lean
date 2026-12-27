import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! # Named LP leaf Q3_1.2: 28 checked witnesses. -/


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

def w0 : NamedWitness := ⟨.typeQ,1,[3,3,3],[3,3,3,3],1351848,[11172,2202,1758,1212,3000,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 19 195 0 0x2883f000df859f87c0037e164b7f000df819057c0037e0400ed11953f0002c4162c7c0019e04017110a23f0009781005c442607c0025e06c4c5400df89aea950037e240171224b454008341003b4890495002910401712195054007f81005c4862b95001fe0400ed20a2054000cc125f950012006c4c0700df89aea81c037e268800700df859f781c037e1400c0219500700180562b81c012024a2007004f8525f81c013e15ccb00007f8970a40001fe15bd80000f7856e1c000d6525ae50001ca41001f8863fc00024f14024f2185d00001f81012b48012b4454cc0004ad0404ad2004ad1149100012b414fbc00196e0534d0004cc85013a48366c0003511402e0a0cf90001566532a00000de04c570003594930180000de24bb50003594900abc8273c00001e0492d0000b34901bf08180c00070b04561000381c512fc0013322441d0004cc817aa900038d25ea38000e3457a7300038d057124001bf115c2e0006fc15704c001bf013de900038d24f738000e3453db300038d047e24001bf091f6e0006fc147d4c001bf01042f046a68c00a56056ce300149b1042f044c08c0074d0428e30066cd50a26c005a05418d9d003de1023d3000f78108e2c003ff541e7b0016815065ac006a6d414a30072df50516c001a1540f9300a8a95028ec00512d404770007bd10114c0018054040b0007bd100f9c0018054085e41a94780295815b21e00526c41294c12fc780281010a21e004a5d428824016815045eb408dde003de042372400ffd507989005a0541952401a9b50511e007aa541442400685503cde0151cd40a2240144b5012a5001ef4404a6400601100f45001ef4403ce4006015128114001aa03b1c45a94090362515b20240526c41851412fc0900a4890a2024094b542880301681508dc240c4fd42370300ffd507980c05a054019e50195030284490510241260541440300685503cc2419c2540a2030144b501291c01ef4404a43006011010e1c01ef4404383006015141a940018e43b1c44506a50000810ec7110355880355846a50000d56041724112fc0006cac105ef082d9000073404096b203cc0007f48508dc00177f141950005dfc1024f140510000c2104063c5014dc2014dc100f3000537010288001e99141bd820135c100510006f60100d81000678800a200044d04021c0019571006c00012f4401440004bd50036000784c4006c001e1311526541916500018c199b614002d00153d100048006e344000900389151526540e8f900001e1ace8040003c0153d100006006e3440000c03891515265410e250000025ace824000050153d100000806e34400001038915024494f39008d8c844dfc080⟩
def w1 : NamedWitness := ⟨.typeQ,1,[3,3,6],[3,3,3,3],3930,[12,24,12,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 473 0 0x146520006268284000c4cf0c8001899b9100031327f200062645c4000c4c7748001898c6100031331ca000c14030931c1000606635e000c0cc2cc0018189d0000602018489cb800303138500061624a6000c2bd512001857a9280030af513000605e9de000c0ae1b80018100c22e194001815c1c00030201845c178003027ba5000614f6de000c08fbb80018500c20fb94001811f5c00030201841f57800302f555c00625712b800c4ae255801895c49600312b829c00625704d800c49ef57001893deab003127b69c006247e2b800c48fc55801891f896003123ea9c006247d4d800c480641e66a803c0851d5000d5052aa001aa07cd40035403ca8006a80435001957aa9240312b8925006257124900c4ae248401895c2e240312b85c1006256dc4900c49ef49401893de92403127b9c4806247e24a00c48fc49201891f890803123edc4806247db8200c480641e663903c2ad9c7204050a38e401aa0a51c803540f939006a80787200d50084e4032af304080c256c8810304851102031508de04032adec0000c05b870000c0b66c0001816b940003c2b8c80001953ef000244a69a0004e14aac00018292d000032520900006499500000c1315c00018a6030000314bb5000060806209cf000060925a0002411d1c0000d230180004a4561000090897e0004e110740009caf552000c240610f51c0006140610f4e6000605e6d8000c4bccd8001896af2000182d5ae000315aa18001e2b5358003c15c49000912030800c22e17000181018400611704c000c0adc600030900c42db880018100c4006116d58000c080c216cec000c2a6490001854c7700030298b80006153104000c0a61300060902a226058000c13de9000612018800c21ee700018100c400610f6cc000c09e7b0001893cdb0003125b8c000c04b6ac001828fc48004890184006107db8000c080c2003083ea60006047b30001848f5880030900c4006107a58000c080c2079ec000c287e90001810fb70003021f380006043e04000c087b30006090f4b000c12165c0006142c4c000c0848900018908a600030211160006141a28000c28337800195040200062a07ce00061405e8000ca80af80018597efc00103117f800205a9a300200b5292001815b38c00602b64d800605302300502a5fb6006054bf2400f025b2480080479bf001808f35a003051e66c002021e91800c043ced000c8879b6005810f32400f02025400c2051c60018108f4c007aa11bc8003541e7b0003a832d6000d50528c0092a0a248009540f930030a81e7200315028ec0026a05148004d405730018a80a68000d5014ac004aa02910004d405190018a8090000305011dc0032a020a000c04040b000ca807860031500bac0062a014880035402250006a8042600555004ec00c2a008280035400f3000ca801c20031500264001aa004380065400750018ab528f001816a5030030203105b21e00502b6412016256c80c0184810c12fc7800f4a5f84804014bf0300f025b20600c047982402008f301803010f309005021e60601e242887801ea846ef005b508dc3001aa0f312003541953000fa832a4802b50511e0092a0a206006540f378033a81e63002b503cc30086a05112004d40a20c006a80a2f000d50144c003ea0289200dd405118018a80a21803d500f450031201e7e0035403200147c0062400df80188801b7800d500363001aa0037e00354006cc006a87e5012200035402a34001bc008a80025800950002a0032a0004e00a55a940900c4b5280200855b202c060a031000842d901200855b200c030ab6400808140aa097e04809152fc0500c2a5f80206892d9004010a3cc0580c147980300c28f300202090f3014030a1e60081a442880901ea846e1205b508dc0400ea0f3018065419504006a832a060255051024092a0a200804d40f309036a81e604025503cc0406ea05101803540a201006a80a212007501441000ea0288180ad405102015a80a2020375010e1c0312021c2803540438300c4806400288900c4801b12031100361401aa006c080354006c5006a800d8200d50fca0244015180031c83c14001b100ca8001320095000248032a0004880c540c28000408484400079004a8000320115000054012a00007002540000d00cad3880003010068010200908d4a000120401a0b64000041401a00708024225f8000601028401610b640001808f300001890384018103cc00028086f600031501e2046e0003c10184003101950001e080f5003100184051000030202540244012100f300030080c50049000c402880006020374030400910051000240806400360001848035002f400184806400610030400a20006020190018400c10021c0018080c20030800d8000604091000a2000604032004880182001b000301030400c10006c0018082a5018200f0c4502000c609901008a000b400191008a000a200191000fc00902001b00034403200784000b4006020012000e54082807840006c0060203940128000240048501ca012400f0800048012040f28109001860000f03f010001b004a20002a0062400048030881b400003c0184800060019500ca00340031000012006040da00488000060030208500244000018030100002804a207940848000012030d00001c030a000030184409200608000014030a00002006540c100000180c1409200608000008090a055004840000020485002a58220ea083600⟩
def w2 : NamedWitness := ⟨.typeQ,1,[3,3,7],[3,3,3,3],558438,[3864,1464,732,732,0,0,0,192,0,0,0,0,0,0,0,0,0,0,0,0],unpack 19 214 0 0x2883f00004859f87c00012164b7f00004819057c0001205953f0005b8562c7c0016e16c4c54001809aea9500060264b4540004819049500012060973c0006097fd4f00018251673c0006014314f0001806230d40004810a3aa000b756c4c07001809aea81c006026880070004859f781c00121595007005b8962b81c016e24016e20a2007005b85005b8825f81c016e165fc870004850a38e400b755a94810342090a2204016e5682f000004859e3400001226463000004818f0400001215ccb0000798970a40001e625bd800006f056e1c0007da15ae500018c0900b28800570463fc0002ca04015c2002ca1185d0000b28100f60800fc0454cc0003d80403d82003f0114910000f6014fbc0011942534d0003fa850039080084c4366c00009904021c20015490cf9000007e132a000009c24c570001f681301800009c24bb50001f689005708005704273c00043804032a20009c1092d0000ca81016988016984180c000054040a381056100005a0112fc000fea2441d0003fa817998c0057344034541a9a3003798100fb504c08c007e6040378412fdb00268814bf24000c00404381079bf0010b810f36c001f2043cc900030050a38c000e45423d3001459508e2c0016e54196b001429503e4c001fb540f4b0002b9503ce4002ca54052b0009cd501464002ca54022e400de621a947800a5015b21e0044a452fc780631890035881e615002dc042887801675508dde008ac5423724005b950798900064d419524011b350511e007bc540f37804015503cc9000ae540f30c009f15014490015dd40510c009f1500f450016e2435e250006a80424916a50241308156c8090112895b201c0060252fc0905fd09004d881e601c02dc142880901b49508dc240ada5423703005b9507980c0064d419503011b350510240b46540f309044e9503cc0c00ae540f301009f1501440c015dd405101009f15010e1c016e2435e2500063904249106d5140002041d884401f220094811a9400026a0100f18802c7044bf0000a4a0409ae10b640002838100288802e0840f30000be20409d22023700007c8102ed44065400000f0402ca5005102014400012a81006a94029d08029d0403cc000a74040234100a20003468102a1880305440144000c15040288000289500870000a25400d80004a55001b000129542bdd500063001e491000fc0041414073840002d0025381000900033e540b2850001b0018305023314000480018044038a401806100009007050109571408c29038b6880001e09720040006c000b9500012000c9440003c017f51000090019c5403b250000180060110112940057d001038800003004d4040000a000b95095714095d10000024e2da240000600325100001405fd440000300671500ec9400000801804403ea50015f40000010280850049942a4a488be604675300⟩
def w3 : NamedWitness := ⟨.typeQ,1,[3,3,10],[3,3,3,3],3216,[12,12,12,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 11 483 0 0x67ad000624abb40018998e0800646635e001910ee08003243b80800c90c8e500625e66a802516a6aa009456cea803114c0aa0094428ea8068108f6a0080402f2800d10050a003443be8800c90efa1803243744701897998e40945a9a3901915b38e40c4530239025100bae40344013b900d17982040c456c88101910a22040424237810215001ac41e45b870001856b94000c157190001854fbc00122534d0004894aac000c0403110c50000c1315c000614bb50003012c4c00060492d000185180c00121456100018112fc00182441d0004897a8e000615e9cc0018101845c2e0006040641704c001895b8c0006456dc4001895b560006456cec001914c26000c45302c003013dce000614f6cc0018101841f6e00060406407d4c001891ecc0006447ac4001911e9600064479ec001910f66000c443d2c00311092d00032424480030908f7000c2423040018908a6000624222c0018907620006141d1c0018906c00006241a9400189068a00060419bc00189046e000304114c000c90402000f24032006100f9c0018101b0000624065400189017a000c24057c003096a68c006156c9b001914bf6c006452fc9001912da8c00344b67f000d12d9b400344b649000d11e6fc00644799b000d10f36c003443cc9001910a38c0065423d30060108e080020423790040107a1000204197400485065ac01004196200481031406564004140650041014a3007810516c002041449004010314088403e4c00a040f4b0008103d08002140f3900a05028ec00604057300295014ac0161405220048103140146401c040480000d1011dc00344046e000d10119400644045c003110114c00944044a0019101104006440414000d10102c003440402000d100fe40064403f00031100f9c0094403de0019100f540064403c30025100bac0124402b5000d100a44006440249000d1008940064402130055100708003440156000d1004ec01844010500311003cc0064400ea001910038400f4400cf000d10026400c44008700191001f8006440075003d103d07981e00c05a947806d16a503006456c87807915b20900c456c80c02514bf1e027452fc3c00d14bf09009452fc1800d14bf0301244b643c01912d903003447985400d11e60f003447982402511e603003443cc7801910f31b003443cc3c03110f30900c443cc1802510f3030124437b24010908dde00c242370c010900d4079890010419530030102880654900c041950c02150511e008041440c0281055403cde003040f3180489018803cc3016040a22402950288300e240517802890144c002240512404950144600e240510c0709012a50034404a640189012930034403d4400d100f450064403cfc00d100f390064403ccc019100d9e00944028f803d100a26003440288c01910087600344021cc0191006de0094400e0400d10037e00f4400dbc00d1003660034400d8c0251001d1003440073800d1001bf00344006d800d1001b3009442a5068401830006a819810018f00444003480091000ba00244002dc02910006f004440012c00910004200444000cc01110002a006440009c03917980240f45a940905516a500409456c80906115b200c0c456c80103114bf02421452fc0500d14bf00c09452fc0200714bf0041544f300b00d12d90140644b640101911e602c01c47980700711e601401c47980301f11e600404c43cc0b00d10f302803443cc0902510f30140c443cc0303110f300809443cc0105510dec10022437b030189019408dc2406241e6030095065424042419504028906540c1424195010109051024065414401018903cc2417240f30204c900d403cc0416140a20302890288040c2405109018901440c1024051020309014404182404a4700d1012914034404a43019501290403440438b00d1010e1c0644043850191010e0c064404381019100d82409440288903d100a21403440288200d100a2040644021c900d10087140344021c200d1008704064401b09025100362c034400d8903d1003614064400d8200d10036040944006cb00d1001b240344006c50191001b080344006c102510a9413900018e41834006310111000d8c0244002d90091000b480244002d102910006e40144001b100d100048c0244001210091000264044400095011100024c02440009201910002440e44000850091061400020428440007f00910001f402440007b00910001e402440005d009100011402440003e00910000f404440002d0091000074024400019011100005c024400015009100004404440000e01110000340844064006129c40003010190018803046a50000c056c80000d1031004844bf000120406400c10b64000301049001840f30000c04062006102370001810288008406540006040c50162014400008503140688030403cc000a0406501c200a2000085031408080284014400060403600019100bd0006440c40061002880018103100188008700060401b00048900d00051000c240c400620061000d800181031001880184001b0006040c5048402a300063085850016800444005100111018c0304000fc00c0400360011105100304000b400c0412500610001b00301031400048004440c5014400c100009003010194000210044448501e4000078060d0001b00c4400054018900012010440003c059101940000c006240c5000024030901940000601644125012400000c018900002c08440000a03110f140790060c5888000024b4140000701890000181044000050591019400001006140c50014000003024900d40000081844125012400000101890194bd083784b700⟩
def w4 : NamedWitness := ⟨.typeQ,1,[3,3,11],[3,3,3,3],940698,[5610,3030,1818,1818,0,0,0,732,0,0,0,0,0,0,0,0,0,0,0,0],unpack 20 175 0 0x5107e0008ac59f87c001158b25bf80022b06415f0004560b2a7e000e34162c7c001c6836262a0022b26baa54004564c968a8008ac1904950011582ca82a0038d258ae540071a49440a800e34925f95001c68201e4200097c4035c40012f8d8980e008ac9aea81c01158b440038022b167de0700456294400e00e34925f81c01c69201e1b80097c4035770012f8d7f600003f09ad6400007e0341780000fc1678d00001f84c8c600003f018f0400007e02dc3800073515ae50000e6a2804ef20027788c7f800016204027790005884617400027782003fc800e1c22a660001c38100e1c40070e1149100001fe0a7de0005d9094d34000bb20262b800073504bb50000e6a280162200277884e780004ef04027190496800065d040189103018000c09045610001e360897e0005d9011074000bb2120019906a68c003ae0a0058904c08c001128a97ed8001c6c52fc90009b1887992001363100e462047a60057c01065ac001d28207c9800e1005a9478016aa8ad90f00154f14bf1e00a2e6297e12001c0c52fc0c00ab3887981801567101377a046ef003b34908dc900064920ca920090a5414478002e2080a5f200f378026dc081e618026d8901443004db120254a0012f2403d14004bc88079c8001e1103aa4a000d5016e551798024022522d4a0481014456c8090133b8ad900e003a854bf0240c536297e01801c0c479807001d42804fcd023709009782832a0602104905102400b88a0798481d04240f30101148480a20601a64901440404520a025238012f2404387004bc8808706001e1103aa4a000c7216e55104974a0001020d12910192c400c9611a940001b000809572009ff0897e00013fe0402e510041c442d9000083882030f0802fca2079800034c8101fe32046e000048610654000889820087d40510000b5f92045fc80278a201e60004bf010288000c6f0a00b28803dea200a20005a04100a2000190a2010e0003214400d80008618800d80010c31045fca0533d40c672080031818ce4040148a0001f800fae04031b200c2d04000b40036002038d140006c008a3020009000387440553a80a02040002401186820d56d405cbe80000f03f2701000120011e220001e00841440002400702a800030026ad1009de800522200000c03642083def500000905cbe880000c008f110000140420a20000180381540000201356880c5140000010143a4c979a20f9438841c4c0⟩
def w5 : NamedWitness := ⟨.typeQ,1,[3,3,14],[3,3,3,3],604,[2,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 449 0 0x98e5000410112638200106635e0010661660010627400011404489cb8004189c2800458929800457a92800417a77800455c37000415c32800855c1c000415c17800813dd2800453db7800411f77000411f72800851f5c000411f57800817aaae00897a74e00495c4ae00495c4ab00495c49600495c14e00495c13600495b72e00493deae00893db4e00491f8ae00491f8ab00491f89600491f54e00491f53600490ee0800490141e66a8030428ea80304021a80145eaa490225ea38901257124a012571249012571242012570b89012570b820124f7a490224f738901247e24a01247e24901247e24201247db8901247db8201243be8801243744701240507998e40c50a38e40c50084e40510a22040950450006b10445bd8000105ae50001253ef00031534d0003140284aac000212ed40004124b40004912fc000c91074000c90121ea38002140487a730008179b600049799b000496a86000896a6b0008902200445c2e0004102200445c13000415b8c0008901216dc40011404801116d58001040885b3b000414c92000494c77000414c5c000414c41000414c26001094c0b001050120f738002140483db3000813cf6000493cdb000492dc6000892dab0008102200441f6e0004102200441f53000411ecc000891eb10008901200441e9600041022079ec001143f48001243edc001143e70001243e04001143d98004243d2c004242cb8001142c4c0010424480021423dc00214229800124222c001241a280010419bc001241008002040f9c0021405e800204057c00225a949002156c9b001156c89001052fdb004152fc900614b6490024479bf0021479ad002143ced002143cdb004043cc90061428e3000d423d3001142379000841974001141962000940340528c00c105124006103e4c006103d08003503ce401a5028ec0041014ac00a10148800850146401a50120001450140046e00304044a002040414005040500100800c500f78008100f0c005500a4400450089400510084c0055004ec00d50045c0045004380045004140155003cc0115003a800c1065000e10014400ab0010400a200144009900544008700344007e00314007500745e607802c40706a51e008903c16c87802256c82403256c80c01252fc7806a52fc2402452fc0c04047982403247980c01043cc2402043cc0c04042377802d41e62401841953001241952404541440c01240f37804040f31803240f30c04240a22402240a20c01240940144900810144600c901443011500f51005100f45004900f3f004900f3c004900f3900490140028f8012401b78014400df8024400dbc015400d8c0144006fc0154006cc01243d40f40006a80b34002f40154002dc03c4001bc04540014401c40012c0344001080354000cc0254000b40344000a804440009c0845a940901240b05b20240295b200c0695b20040514bf0241114bf00c0294bf0041052d90040291e600c0451e60040450f30041050a20240b501d023709012403406541008501d01950302141950101a40b405102408505100404903cc241b503cc080c903cc0410902880c0650288040b501440c085014408069014404105010e2c051014004387012404385014404384012404383012405000a224049006c24051003624091003614055003604049001b14049001b040510f503d00018e42cd000b4c031000b440f50006c411100048c0310004840b50002641150002540f500024c0f5000248151000244251025029000020470900007403500006403500004403500003803100003405501129c40001040c80311a940003056c800014405005200c44bf0000c103201042d90000811e6000049014014803103cc0003040a808dc000a501a00840654000610250108051000081015010804100f300040405404a00440288000610150188021005100040405000d800089014004800bd00041014008802100288002040500220084008700081021001b0002040880110014400104050032008400360008101400c80210006c002040d407c024c5a10006305a04084000fc0281000d800510240204000b4024102500024001140d401302440006c0201025005004100012004040d402c02c40002402c107d01900230000783a040006c01c40005401040f000012004104400880000f00410150000300104108000090081044010800006004104401c8000030041000028071055023000002408d00001c04502400480000180c503c0088000014085015000004011403404200000301140f0032000002031409009200000103175885410680⟩
def w6 : NamedWitness := ⟨.typeQ,1,[3,3,15],[3,3,3,3],763916,[7784,2066,1540,696,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 19 206 0 0x3f44826740005f05ff7d0005701005704654fc0009e0400fd118b1f0003f4145a740015c050c7d0005701005704288fc0009e04015c10981f0002781825cf0005f25ff53c0017c9459cf0005f250c53c0017c165401c005f258ae070017c928801c005f2497e070017c90a2204055a25ccb0001470900868870a400030215b8700030c896b94000a2c1404b22002b8118ff0000c5c100ae0800ed446174000414040872200775115330001c581021c8801dd445244000716053ef000784c14d34001c0d0401b22002b810d9b0000ae0133e400072214c5700030c892ed4000c320404b22002b8109cf0000c5c100ae0800ed4424b40004140408722006191060300021c810309c41584000ad6044bf000703491074001c0d052fdb0065d414bf24001660479bf000efa10f36c00492443cc900059850a26c0026314004f5003021023d3000c08102b80408e2c00321041e7b00098c5065ac00e0114145b00109c503d2c00fc5140f390054301028ec0042704052b003f145014640150c141308c012dc21a94780155215b21e0090624021e412fc780d53494bf03002ae043cc0c00ab810a209003e0242377802680908dc90034c2403e0201e62400dd810086880654900906040683201447800ae010510900094240f378091b0903cc300828540a2240025150145e00167240510c020a0100f45001b12403ce4002a890bbe14001aa034fc44001080446d50002701670c41308c012dc21a94090132e55b20240906442343c00900a12fc090288050a200c03e0242370902c50908dc0c034c241e60301d58906540c04a82414409024ec905100c0094240f309091b0903cc040ea0240a20300250501442407df140510103a815010e1c01b12404383002a890bbe140d3f100018e408121400099018df50002440b8d4436cc50000810c76110015080465c46a5000110e0403802014c3112fc0004ef010470442d9000113804179b103cc0005190104d88800194408dc0001d9041950005680505100019b424020650178f2011f6100f300047d8102880019b404083d201766100510007778100a200039524013d50021c000960100360004f114006c0013c51053b940a32900018c14a2904003f00b70c50fa644000b401d840414e3500cb310001b00d5d410004800a80d457fc10000901093011297940a1d505085c80001e0db68040006c010bf100012003764407d4400003c02b58100009005ba5408402000018053d81016e9406cd080000300a20040000a010bf11297940000242875440000600dd91005710056c0800001402161400003016e950022540000081c24240643501b1d200000102494597c608beb1843751c0⟩
def w7 : NamedWitness := ⟨.typeQ,1,[3,6,6],[3,3,3,3],124656,[360,720,360,360,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 17 463 0 0x93f90002d0593de0002d0591710002d0591560002d058ee90002d058ece0002d058c610002d098c460002d0589d0000348589cb8002e8589c70002e8589c28002e85892e000018189298000181891300001817aa24002d055c4240001855c3280026455c2080001815c1c00001855c178002ac55c10c002c453db780003051f7280030051f6080001811f57800348189da8005b8989da2002e8989d9c002e8989d96002e89891d8000181890280001817a7360004895c4960058895c13c0001815c1360087095bf9e0018c91f8960057091f53c0003091f536008589799aa0094015b3aa00830100f2a005a150086a005a150050a000cd55c4924001895c4918001895c4908009c95c2e24001895c2e18001855c2e08009c53de92402d053dce2402d051f892402d051f8918001891f8908001891f6e2402d051f6e18001851f6e08001851f382402b8500b431e66390384156ce3902541414a39005a540f939005a5403c39005a540213900b45403c0c7982040a7090512040169503ce0401695012a4400c7500da0400795006e0401e15003804033d56f600002a016b940001b054fbc0005a014d34000750912fc00075051074000750500ba21eaa4000b414006087a8e0005585016e21e9cc000ba1402a0879b6000048500ae11e66c0000c05abc8000ba25aa180022225a9ac001680571240021c2570b80021c1405b885c130005a0500b4216e30000ae1402b8800ae116dc40000604026480162116d580002104006680162116cec000a085338c0000c153248000b42531dc000b4153170000a8253104000a82404ec84c2600065454c0b000b4093de90005a093dce0005a0500b42002e843db30002d013cf60002d093cdb0002d052dc60005a012dab0005a051f8900087091f6e000870500c02005a041f530002b8100ae207b30000b4147ac40016224030081e9600057050148a0015c41e7b0001f21102300003050fd20002d050024203edc00090143e70000a8243e04000a81400f680f66000a4a10f4b000b40904020002d1503e70002409017a0002415015f000241588bfc0031016a68c007a016a524002a0d5b38c005d054c08c0132014bf6c00908d032bb12fc90007e94b6490006a3405a041e6fc0014010034b079ad0016194799b0003e043d2300168043ced000e2343cdb0025a343cc9003841428e30010e5423d30010e5414a30010e540f930021c540a3b00015540480000a21402b8401050002d010102c000df50100800204500fe400079500f0c00715501c25002eb000a5140291000b454022e00079d4022500079d40213002dc54017100031d4014d00019d40b594004ec00360500414003a35003cc0029b500384007095002ac000bb500288000eb5002640048d50021c002055001f8002d15001d400709588b150031016a51e007a096a503002a0d5b21e00a0094bf1e013e014bf0900b40d03f0312fc0c00482405a081e6150020011e60f005a091e609002a090f31e005a090f30f002d0d0f30900b10d0f30300e1090a21e00439508dde0070950511e006fd503cde008715000c2003d2000b40403d14006f5403d0800ae2403cfc005a54036780177540709400c320028f8001504028980018240288c00b454021d8006f54021cc00605401b7802dc540147c0057540b5940037e003d8900375000df50036f004395003690043950036600060900363007095001c5001a55001c2001515001bf005895001b9004095001b60030d5001b3007095095850006a80438340063c013654001bc00c2540012c00865400108013654000b4003854000a80074540009c017255e600900b434037086a5024027856a5004027095b202c006055b2028006090242216c809009a156c80301c6256c80101502402d0c00fe212fc09029e152fc0500ba352fc030118252fc020024152fc01037824b6401009c147980b0018247980a0018147980301c624798010150243cc0500ba243cc030118243cc020024143cc010378142880901c5542370902b554237030006541950300a254144090240540f3090339540f3010108540510300ae540510101085404a47001fd404387001fd402d0800a224045c500a204011b50087040055500511800c75003624085850036140169500360c0169500360402835001b2401035001b1800195001b14022f5001b0c00a35001b0800c75001b04028350ed05010e100018e413b0d00048400c1500026400d150002540099500024804715000244056150e245010e100474300008104382400025001e5400019003c54000150044540000f0012540000e012c540000d0168569c4000168165f80001682402e8c01e82007a046a5000087015b200004305032e200b4044bf0000b28101d620084042d900009a011e600002d050300200b4040f30000a8010dec00056550ca8000565500183005a0408dc00079810072101950002f404060140024300588405100003f0100d8500090c021c200870403cc000bd0100ba5007c880288000870501445008708021c1005100024004001940156200360000b4140174800cc1002f4000ed0407748020a100288001050406488020a10021c001500405a08006c0005885004e200528400510004c81021c2008d0400360005401021c2008584001b0005b8104f85010e1007ec30006302a1814005a00168540051000f254003f0010b340036000b4040099400f33006304000b4009c010009000689501ae5006ccc0006c00858101ec5000a900168100012001ce0407b140168300eb840002400a08100021005a1504f85010e100001e01fc8d0001b003c95000150042cd00012002d0900b4500318c0000f00ab090000c0068950174500618c02d02000024004e04087140000600b409021c5005b8c04e0200000c00b4041099407c2400858c4170200000942b41400007006334054100396200000600d21404e10026a20000050438140000400ba540318c004e20000030276140571002fa200000204ec14057100063300e88800000416805005851236081ecc1269100⟩
def w8 : NamedWitness := ⟨.typeQ,1,[3,6,7],[3,3,3,3],53790,[180,348,180,180,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 15 428 0 0x93f900054164f780015059171000541645580015058ee900054063b380015058c610005406311800150589d00005a16272e00168589c70005a16270a0016857a8bc00541570ca002b855c2bc005a15705e002d053dcbc0042147dca002a051f6bc000c147d5e002b85a8048000626a01080168989da8005a262768802a0989d9c005a262765802a095c4a200482403c2171258016815c136009c24f7aac003011f8a20048247e258012011f536004e05e66a80438100f2a005a54021a8016957aa92404815ea389012055c49240062571246001895c49080062570b89001855c2e180061570b82001853de92404e14f738900f051f892405a247e246001891f890805a247db89016851f6e18006147db82016857998e410e1428e390169508f4e40305414a39000d500f0e402d540213900b55798204210256c8810108905120402d540f38100b5500da0404e5401b8101ed500380402455bd800012054fbc000ae1534d0002b85273c000242492d000090912fc000ae0441d0002b897aa9000ae25ea38002b8501808018047a73000480404221e6d8000305799b0004e25aa18002b816a6b000ae040ba2171240013855c2e00108140ae21704c002d05016885b8c0004e1404e216dc400168502d085b560004e1404e216cec002d054ce30000c1532480015014c77000541531700012014c41000480530980057054c0b0015c0409c20f7a40004813dce000ae140602006c10f6cc000f013cf60004e24f36c0013812dc6000a804b6ac002a0102e881f890004e147db80042050180802b841f53000540405a207b300013851eb1000a8140ae207a5800150102b841e7b0005404408c0003050fd200054043edc0015010f9c00048043e04001201003080f6600150043d2c005705040200030040f9c000c15017a0003024057c000c1588bfc004e15e6630028816a52401e0156ce3004e055b26c017a056c89007b014c08c000c152fdb0088814bf24040204b649005d851e76800a80479bf002b851e6b400ae14799b0049011e624012c043ced005b850f36c028c043cd20015010f32404020428e300229508f4c011a54196b0013950528c0006540f9300145503d080021540f39001815014ac002d54051900181501050006014040b000315012040100800060403f9001695004ec0012140105001ed5003cc00185400e10021d500264007b540087000615001d400875622c5400f096a51e010e25a940c025895b21e00c0256c83c006015b209001e052fc780a5014bf090168252fc0c07f892d90300242479854046891e60f01382479824012090f31e00b4243cc54003090f30f00de043cc24054090f30301bc2428878021d508dde00875419524015d50511e0087540f3780421503cc30003540510c000d5012a8004e2403d2002b8900f4500605403d0800c0900d9e00a6d4028f80337500a26002a240288c0091500876001554021cc00915006de0106d41745000df8006c90036f00215400da4009d500366002a2400d8c02ad5001bf002154006d800555001b300ab5465a5005a4016830006a80ac810019b006c54002e800415000b7000c54001bc00d950004b008e540010802c9500033009854000b402e950002a00d4540009c059956a50240d215a940100f055b2028024240ea216c80900c055b201c060256c803026095b20040961412e212fc0902c854bf014060252fc03011054bf008024252fc0106c053cc01c06024b640100f091e60280241479807018091e600c0982479801025850f3014060243cc03011050f3008024243cc0106c050a20240e4542370903cd5051024135540f309057d503cc040815405101020550150800a2240121400d890150900361402d5400d8100b55001b1402d54006c100b550cf1409c100018e41bc34002d900295000b4800454002d1007150006c4016540012500715000484054540009901e9500025407a5400093017950002480d6540009104a951d594084100002042ac3400045002150000f401a540002500895000064038540001500995000044002540000e01e950000340b2540ae225f8000018105b88031846a5000168056c8000378907088064844bf00015c04190200a810b6400036811e6000054141ec2010e103cc0004b010ca8000a55417a202370000781065400198040d25006020144000288102294054080408403cc000f60408a5004820102100a200012010229404088040840144001440405a200360002a050019402a0400bd0004e040f6200d810028800288105288025840087000900405a2005a1001b0002a01021080150400510008404108201321000d80024010408805284001b0007e042d05021c40006300738d001680006540051001215000fc0204040364020a100036002281030100d384000b401860410e5000240027050411407c840006c0192040ae500cc4034e100012004c8105b94022900e4040002401bc0427c50210403813000078711090001b007e54048500005400a8900012005a24042500ae40156200003c016810000c00ce541385004e300d820000240198105894000060066241625028e200000c0288106c140f7900150c4b908000025e00140000701b05034900000182162407e401742000005082850000100605412020000030450502290070880000082641408a402d6200000109905022943c4889c9c4e3880⟩
def w9 : NamedWitness := ⟨.typeQ,1,[3,6,10],[3,3,3,3],808,[2,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 471 0 0x49ef00011645580008b1d9c000458c4600022c3068001259eb400092929a000492aed00024cc6e000096271c0004ab884800455c3280022ae0bc00114f789000ca3f04800451f72800228fabc001142d090008b500900041891d2002480887aaab0020bd39b00105712ac0112b893800495c13600449ed9b001247e2ac01123f13800491f53600408647400125e66a8009a14754004d052aa0026803400f2a0018ae1712011570b82008a7bd2480253dce240328fb71201147db82008ab671c805100e81471c806d00bae402880277201440383cc10201b56c88100a20a240804903ce0402a803702012414a0290001ac4146b7b0000105ae50000829f78000c54d340006080244aac00010976a00008492d0000822b080002112fc00060883a000315eaa40008af51c000857a7300062bcdb000115e66c00082d5e4000416a8600060b53580020571240008ab85c000c500900211704c00082b718000850090b6e200045009001116d580008202116cec000829924000414c7700020a62e000105310400082984c001054c0b000829ef48001240141ee70001940341ed9800184f3d80008a79b6000452dc60004296d58002047e24000923edc000c5009002107d4c000823d98000851eb100042804800883d2c0004101083cf6000410fd20002287db8001043e700008a1f020004501901ecc000450f4b00082871e80012433e4000921692000450b1300024848900022423040008a11160004506a500020834500012419bc0009208dc0004904020006481f380012405e80009202be000496a68c0040ad9360014404600244c08c0020a5fb6001152fc9001225b36800210f48c0020879da000843cdb000821e648009100a81471800cd029811e980141065d0004680540098031014a3002820a248004101a801b00f9300442079c80181028ec004680a5600334052200082028c8018d012000042808dc0011404140018a02010008500fc00042807bc0014403c3000ea01d002eb0018a01488004500894002280940084c0012802f40014403a0027600414011700102008700045004140080801e60010400ea0008a0070801450028800228013200414007e0008a003a8014588b15001080707981e0046808c6a51e0080b528180134038008c5b21e0040ad904801052fc78050297e120101022097e06004d2d90300168f30a802047983c01023cc1200610f31e004087987801043cc2402521e606014d0654c002080480654900108288f001d41440c00d2079bc00d503cc3005a81444800d40a20c005a028bc00b501449003680a23001240510c016a025500089009002544004100f480040807a280224028007a10010403cfc008201b3c005100a00147c008900a2600448051180124021d80112010e60049016800dbc00a90128006fc01490036f0044801b48032400d980112006c60109001bf0044800dc80224006d8010200366010904280840006a8091a0031e00cd000b7004680037802b40012c00da00084012d000330036800168043401a0001380645e600900e2d4a0480c50160b640480855b201c014ad900601156c801008a04c12fc09008a97e0081051e601c0148f300601147980100a21e600811100a814404806d08dc2407a832a0801241950301ea02d014409005a0a2008049011807984812903cc0806480cc03cc0402481440601a40a20100920288180f501440806a80a202042404a470092014002889010a00d8480510051180248090003624022801b0a012400d810092003628049001b04028819409200630006392e0a0016880910006c401a80024600b40012100620004a804d000248028800122034424a01900002040c68000f200d400025006a0000c803500005402680002201540000f00aa0000700d500003407a80a4a71000050cbf000022402600880148d4a0000e15b2000028805001d004912fc000182032008216c800020479800009200c008401240f300006080940050195000061009803202370000820120032032a00028404a010800c80a200002100a8013008400c403cc000808054019002900a20000c201d00a40104014400050805000d800042808400bd000208050020801440008100a00120062004380020406200360001040620028800104028014400360004080880208003600081022811400063003da0150005a000a20230003f0018a001b0005101a00610002d00202015002601040006c00608090000480042805401a009100009001820ad006801cc0001e0a0480540001b00288000a8030400048008201c0044000078040405a000060020404a004c0290000120101016800c0084000030030405a0070049000006010100002c01a81b404600331404000012461400007008a024000006020a03c002400000a031401a000008021402600c800000c02280f0011000001010501e0032000001030a3020e6241c0⟩
def w10 : NamedWitness := ⟨.typeQ,1,[3,6,11],[3,3,3,3],1240,[4,8,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 456 0 0xb23e00042d7db000226b4b800113554c0008993de00042c8ab0002163b3800103188c00085860d00042b3d680021525340011255da0008998e500042bd5120021571090010ab865000855c17800429ef12002147e090010a3ee5000851f578004285a360020422fb0010b5009000810111500840081a80360040d3be900226247480102f555600897aa960040bd39b002040442e255802040442e24e00205712580112b827800890110b826c00813deab00449ef4b00224f6cd8010202207e2ac010202207e27001023f12c00891f53c004480881f53600408090799aa00c0851d50020404a0079500245ea389010ab85c480855c2e080429ee71202147db89010a3edc1008501281471c808501202408280d07982040e482890202240f3810112025600089006e0404a80d4042000358830d6b9400044a7de00062534d0003125da80008924b400042897e00062441d000302f552000857a8e0008280880108f4e60008179b600042bccd800215aa180020ad4d6001055c4900042ae1700061404401045c1300040adc60004140442db880021404400845b560004080880108b676000814c9200040a63b8002053170001029882000814c2600102a605800814f7a40010a7b9c0010501100210f6cc0010279ec000853cdb0004296e3000414b6ac002023f12000851f6e000c2808802083ea6000811ecc000828f5880041404400841e96000408f3d8006143f48001021f6e000810f9c0004287c08002043d980040a1e9600205091200084847b80041423040010a111600081068a00042833780021410080021207ce00105017a0008280af80041622ff000a2f331800515b38c0028ad97e001056c9b0018ab644800814bfb40020a5fb6001052fc9004025b24800411e6fc00228f336002047989001021e76800410f3240102851c60015423d30058211bc80081065d00080832d6002541959001020a248008103e4c004a81e96001140f4200102079c80415028ec004280a560085405220020a028c80415012000082808dc002140480082800404040200222024003f00010a01ef001110043800428020a0084400ea0020a0070802050028800408013200814007e0020a003a802057981e006880506a51e00e0b5281802040c82d90f001056c824011297e3c04014bf09010481f04bf03005496c81801840840f30a802047983c03023cc1200e91e60300248798f004243cc3c01a21e61202290f3030140832a600224084032a4801041440c021203d00f37801120798c002903cc300da814448010405178032a01500512402020288c01010144300ca8108012a800408088012a20040807a40060403d140202024003d08010201e7e008100a3e004a80513002040288c0112010ec00910087300448094006de0084801bf0082400dbc0212006d20189003660044801b180824006fc0212003720109001b60044800d98082434a06900d18003541601000b700ca80037806440015c012a000a201110004b010a8002100844000cc02220005a02d500027022abcc0120145a9409018ad4a0080895b202804481905b2024022ad900605a56c801022203412fc09030a97e0180e94bf00414896c80202247980a010a3cc0181691e600408487980603a43cc01050a14404811508dc24084832a0804241950302920a204824905100404481e6120c240f302030a07980820902880c02481440202240510401120288181490144080c280a202081402889020a006c4811100361404a801b020224006c5011200360809502281c4000639011a00168815100049402880024203540009901220004a8111000248068800122094450a031000020418680007e01540002500aa0000c805500005402a80002201540000f012a0000701550000340ca809097e00004081c80288d4a0001815b20000488090039009112fc00030204200d216c800078479800010a02400c402040f300010080940ca8000c4846e000a24064032a00070404a02480510000a08094059005100f300040202500a401040288000a080940590061005100038201b0001850120017a0010501200810028800202024004401840087000808184006c00040818400510004080900110081000d80020202400440204001b0008082540ba000318018d0708001f8018103a0001b0010503a01410002d0060200120005500a81410001b0040205401c200024004040e80784000240180845403200a320840000f0880402a00900001b00448000a806240004800a2064004400007804040aa00006004240ba003001180a2000024030207500480188000060040819403200e200000c02020b50208010c000024ac480000e021408800000c08140a800880000141428094000010044818800000c0c28150021000001030502a0082000001070a56237022280⟩
def w11 : NamedWitness := ⟨.typeQ,1,[3,6,14],[3,3,3,3],3698048,[10688,23976,10688,10688,0,792,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 21 531 0 0x514224f780014e0164cf0000514064c840005140405380491560001450190b40001450190990001450100514123b380014e0040538088c460001450185860000e201856b0000e201664e0000e20563c60000e205613e0000e2016123000227095eb60000e2055e9b0002270948c60000e20148ab0000e201298e0000e20127060000e205247e0000e20524630002270921f60000e20521db0002270989d0000ad30589cb8006e00589c70006e00589c28006e005892e0001a80589298004180189130001a80188f800020b017aa24008c8057a778006e0055c424003f3055c3b800226055c370003b5055c32800863055c20800619055c1c0009a9050219011705e001b7c04f789000fa414f74a00061014f6de002190147dee000514147ddc000ed4147dca0015dc147d820014e0047d700026a4140578041f578006df010b42400145010b3b8000e20508ba4001450508b38000e205891d8001a809891d20001a0989028001a8017aaab00432097aa96000a3095c4ab008c7095c4a200064095c49c003aa095c4960063f095c13600c7c093deab003d9093de96000a3091f8ab00888091f8a2000a2091f89c003aa091f8960092b091f5420003e091f53600f6809008bbb1e66a8029c00428ea800a703404068005300403093400f2a00477417aa91000e2097aa9080184097a8e080184055c492400a3095c490804d5095c2e240106055c2e180063055c2e080538053de9240538093dce240538091f892404d5091f891800a3091f890804d50900e44207db890069c147db8600418147db82014e0147ce0900e442405380c7998e407b805014e05028e39014e034049b80018194046e9001fc14046e60018c140213902b5694013b902b569407d40c79820418dd0905120405381503ce04053815012b00006069012a440663a9006e040538150825440006b10707735bd8000026c153ef0002ed40534d0001ad4144bf0001ad40441d0001ad40403f3087a8e0007c2050398c21e9cc0010c815e7b000038805e74400038804059b080028c11e6d800061004039004799b000432016af20006e0056ad7000145016abc0000e2096a86001295056a6b000cfa055c2e0010ed050398c2008c7045c130000a30100384216f08000190156e9c0005141407a8085b8c0003aa0500e40200390045b710004320101c7820063f045b560004d501023202008c8045b3b0000a2014ce30000c6054c9200067d054c7700067d014c5c0005b7054c410005b7054c2600176a094c0b00176a013dce000bb505026102003d9043db3000538013d2c0000e2093d110000e20901c7c20f3d800028c14f36c001f0824b8c800051414b85c00051424b7180033e814b6ac0033e8147db80043b4140a700802220107d4c0013540400a2041f020000a3011ee70001450901ea0207b30000ea81407a8081eb10003aa05010c820092b041e960004d50102130200511041e7b0004d50110230000c6050fd200067d090001c203edc0019d8143e700016dc143e040016dc143d98005da8243d2c005da80439600003182438f40009ec2433e40006d4242c4c00051404222c0005141410080020c8040f9c0010ac2405e80010ac14057c0010ac05e663002a8635a949003317156ce3004606356c9b0017f80402ec0c5b22400567c14c08c00569814bf6c016eb0d07ba8312fc900131b04b6490029c03479bf001d511403f30c1e6b400361450f3b400a70010f36c01940c10f324023b0c5014e05014a3001d0c140f93001984340f39005da8340519005da80404800021a514046e0019e914115444010500053801010080149d4500fc0002d10100f78005fe0500894005fe150084c009f6d5005e8003b045005c4004d515004ec00d9fc50045c012a98500438003cc41004140209505003cc0199d45003a800aef05003840209505002ac0028a1500288003cc450026401a97050021c00b9655001f800aef01001d402095057981e003e10d0286cb1a947801138a5a940c011c8340590ec5b21e00986295b209005fe09069cca12fc780371f852fc2407970252fc0c08b38347985402ed42405db0c1e60f0014fc91e60900a70090f31e00a70090f30f001f2cd0f30901b5d010f30301b5d010511e009401503cde00fbd0902889001cc150145e001450d012a80090569012a200376c902c41a003d20014e00403d1401c2c2403d0802ae72403cfc013902403678021245402433403167a0028f800065840289801400240288c006b524021d8015f104021cc006b554045614006de01521a9005220001ec90037e01fe7a90036f00ab4550036900761d5003660050001003630115541001bf00ab449001b60057c41001b301155550b4cfd018c110001aa043566d000d20016c4d000b700609550006f00ddd4d00066001d00d0004b00609550004201d568d0003300675950002d019e94d0002a00c115500027027c68d79802403f40d6a50240b1ec95b202800470900284316c80904f04256c8070083b156c80301bf0156c801014e0252fc090794c252fc050166c352fc030089c252fc0200948252fc0105698147980a0011c14798070083b147980301bf02479801014e0243cc050166c343cc030089c143cc0200948143cc01056981423709039505419503022402414409012a8340f3090483c240f301014e02405101014e01404a4800181a40438800181940438700d242405540800a2240b9ba5006c24059da902bc6a000d89019f41403491400361401ef0500360c00c609003604053809001b24007f05001b14053805001b040538091282c504b9a100018e43cd40d000b4800068d000b441d39950006c4191c8d00048c00788d00048418489500026419ab150002540bbd0d00024c09680d00024814101504074500009108f0834724914087684021da0c000204f28689000114018c150000f8019a150000f402329500009403348d00006403349500005403621500004402a6150000380d1615000034104a9500061129c4000295f065f800029c024059b0c03d14200a88446a500012fbc15b2000067d0906be82011b3044bf00015c201049832013b3442d90000c50011e6000067d05078572014f8440f30000f61010ca80012f1090011c300a700808dc000ffc0103ef4101950002bd804059b14009483012dc0802500101440001948040500140101c3017320803ef4100f3000557c0404561406050200a200037c414242c080440810051000409c0401ec48038f59003600001818407270400bd00096301019e9201463c400a2000aef01026a82010b5040087000b6e0103f101001b00017f80405194801803100144002aa00409aa08057b41000d8002db8040bb50804d8c10006c002fb4041bf194098c0403577cc0018c15f6385043b450005a001a8404101f8c000fc022af01000d800bb505023904005fe0c1078410002d006fac040c7b1400090001730d036d5500e070c0dd1a10001b0050500407b7540004803c2b850402c50558b040002403cf0010a9d05012321009f86b0000789e0b60404bcd40001b0093f8900d243000054027e02400048014e024077114009d440007c4c002e2200003c074d4041137d40000c002fa810318b5007de0c034ce200002406ae80410d4d4011044007358800006017fd010435350027510001f1302b60080000301fab010738c50209510045bab000009711c82400c60c00001c04d50503504400a7008000018139b050309c4020da080000140e56050057550000040385a2400c60c07a782000003002c8140e071009d9820000020416814045d100ea28200000105bac163fd008c43ff12337f40⟩
def w12 : NamedWitness := ⟨.typeQ,1,[3,6,15],[3,3,3,3],482,[2,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 8 370 0 0x93de0008b22ac001263b380024c6230004989d00008b139700116271c0022c4e1400457aa24010af4ef0011570ca0042ae0e000810222e0bc00813de24010a7b6f001147dca00428fae000810220fabc00815c4ab0092b8938012571258024ae09b00491f8ab00923f13801247e2580248fa9b00495c4924092b85c481147e2490248fb71204501202408a023748215e608108482890205503ce040aa01b4081540a800dc081241200035882353ef00040a69a0004912fc0009220e800125ea380042bd39800c979b600092f33600125aa180042b535800855c2e0018a0880222e09800410242dc6000450242db8800450442dab000450422d9d800414c920008a98ee0010531700022a620800414c260020a981600414f73800429ed9800c93cf60009279b600114b718004296d5800851f6e0018a0880220fa9800410240f66000451eb10010a0881e960008a3cf6003143f48002287db800450f9c0008a1f02001143d98008287a58010504020008a07ce0012405e8002280af800456a52401cab64d804156c890070a5fb601814bf2404c25b2480414799b00228f31200410f3b401421e6d805943cc9013081e96004103ce4030a029580104051900c28090000c5011b8010a0c401050010208401008010201f80031403de004280522004500894008a008700114010500a2801e60085003a8018a00708071400a200228013201450021c008a003f00314007500e2c458a80496a51e0192b643c02056c83c014ad90480494bf1e03d297e1204a52fc0c09084207985401081207983c0708f30480a91e60300521e63c01043cc3c0408798481090f30302021443c01542377802a81501447804483500f378024807a4004100f4500aa01e84012403cfc020806cf005500a3e019200dbc03241a8006fc032400dbc044801b480490036301920037e0224006cc064865022014c001aa0c02001a400d4002f404a8005b81750006f02aa000ae00d40014403a80025815500042042a000660454000b40fa80015011500027066ad4a048225a9401022ad90120c95b201c092b640181156c801042a5f8121494bf01409297e008514b64010228f300e0451e600c0923cc0082243cc050228798021450a202412a11b8482241950304482881209503cc242aa0798101540f30104280a202085010e1c09204800a22408a006c4822400d8502a801b06055003604092003628114006c302a800d8204908a0640006390868005b2075000b480ea001688554001b107a80024a09500048c06a0009084d4000990aa80012a15500024c1aa0004906540009115a93503200004087340003d01a80004a05500007406a0000d00d40001903a80002a03500003812a0000683565f8000448420188d4a0004056c800064852028897e0004042100c42d90001020281e600004a14806207980010106406540004108dc002921080654000820540a402880008502a06201880798003040a80c80620144000410e4031005100060822003600022811002f4004082201880144002041100c40087001020c8006c000820440051001820c8062001b000810640310006c0040845032014c0018c1402002d00204388001f80804003601228140708001680d041a80500009001020d40260c10001b012081406880009008041685440002407821d408808300007890481500006c0448000a80c90001200820340c400007808104a022000030020835009818800009010213406400003004106a0c200000c060855042008c000025e8a0000381141a00000305141a00c800001428a00002031419000001831412010800000838a05012400000218504a5922e09380⟩
def w13 : NamedWitness := ⟨.typeQ,1,[3,7,7],[3,3,3,3],6864,[60,18,6,6,0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 137 0 0xca9f8003158b1f000629440a800c925f9500182d4d5400605a9a390662b529021389732c00018ae1480003040490018463fc00030202446174000602048802422a660000c10244006114910001e0a7de0007854d34000f0a6cd8000324cf90000608062004884e7800060404904968000c04091030180015040f102b080009144bf0003c2883a0007816a68c0210298118033152fdb005e0a5f92003c51e6fc00b8a1e6d8002143cc9001e080ae6000757981e00302d4a3c048252fc7806c4a5f84809091e61500b921e62a00c043cc3c012487984800c103cde000ea028bc001d4006a818ca80013807956a5024318ab640481c156c80700e2830212fc0909c2a5f80605454bf004018a3cc03817143cc03020287980200c903cc240aaa02884804d4006391aaa80013202d5000244022a000408cf540001504ca80001a07d5012400911a940004e080f20060897e0002d0405905b20002e040f1000c40f30001382030808dc00030a0ca80012141440001ba82120120807980018040a200036281b200f080288002404512803100018c14a0a0028800254003f001808005a0144500090004aa000d802d5400120040a815404088000480360454280003c00c440006c004a8000a8030104e40000780a810000c004aa0001202d5400018040a80c5009200fc80000302b82211407282c42000009564280000c01d50248027200000500c280000603950000080baa0254018800c20000010782cc5212189c5c0⟩
def w14 : NamedWitness := ⟨.typeQ,1,[3,7,10],[3,3,3,3],471,[2,2,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 438 0 0x5c4ae00495c4ab00491f8ae00411f8ab00495b3aa00510a3aa0055015003ca80144021a8014570b8901156ce3901440740a38e40a500bae4051004ee40510141e6081012404abf01240368100d40290100a401b8100d411404c0006b10535ae50000953ef00020534d0001940644aac000414314000452ed40006100a0b130001949cf0000a492d0001a46030000844bf00018441d000185ea3800115e9cc0011570b800215704c002156e30001156dc4001256d58001156cec00115309800215302c00214f73800114f6cc001147db8002147d4c002147b30001147ac4001247a580011479ec001143d98002143d2c0021424480012423dc000a41d88000941d1c000a41b00000a41a94000a41a280008419bc000a41518000a41008002a40f9c0021406c0000a40654000a405e8001a4057c001a5a9a300105a949000856c9b001456c89000853023001152fdb002152fc900394b649000940301e6fc00250f48c00210f36c00450f32400b10a38c0055031023d300104237900114197400094196b00194196200114195900104054031014a30010414490010420403e4c004103ce40145028ec0061014ac00a1014880045014640141012000045011b800450112800450105000510102c004101008004500fe4008500fc0004500f9c00c500f78008500f540085025002eb0014402b50010402910021402490011402250021402130014401c200114015600114094004ec00d1004140105003cc0085003a800850038401450033c00510026401110021c0085001f80085001d401457981e00316a50301615b21e00315b20900e15b20301514bf1e00614bf09012905a12fc0c0484f30840184b643c0284b640c04a47988401847985401247983c02047982401047980c02043cc3c05043cc2405043cc0c0a4428878015405408dde004908dc300550654c004106549008906543004905103008903cc600c903cc3015502889008903d00a20c00840512402040511801240510c052404a88022403d14030403d08022403cfc035403ce4008403ccc02d405000a3e004100a26004100a2300a90087600490087300b5006de0051006cf0049006c300690051f00490051300690037e00490036f00c9003690029003660049003630169001bf00c9001b90029001b60049001b3016909502100c30006a825040063c03c4002f401c4002dc05c4001ec01d4001bc04440015c02440014402c40012c0444000cc0344000b40444000a802c40009c08d5a940902140905b20240455b200c0c55b20040514bf0241854bf0140494bf00c0854bf0041113cc02c0251e600c0c51e60040450f30140450f300c0910f30041110a20240b508dc2413507982804500a01950a01141950401a41950302a40d405102402505100404503cc2419503cc080e903cc0412902880c04902880406501442404901441002901440c0b50144080a901440410901291c04501291402901291002901290c04901290404901500288901440288500a4028820114028810224021c900d4021c500a4021c20154021c1025401b0900c400d8b0154070003624025003614075003608051015000d810244006cb0154006c90144006c50194006c20114090001b0404504504500018e410d0018c4091000b64031000b48031000b440b10006c405500048403100026409500025409100024c0550002480b10002441310a501100002040ed0001140b10000f80310000f40d50000b40310000980350000940d50000740b10000680350000641110000541150000440f500003c0750000380f10000341d500c00a4a7100008101200c46a500008101401444bf0000c10310b6400030407000a01440f3000081012004408dc0004102a01950000840d402201440001140d4042008403cc0004102d00a20003a409404a00c4014400021014003600011402f400214050041002880010407001200c400870002100c0084006c0002100c00880051000250240048031000d80010407001200e4001b00041025031004318040018c0c010014400510130044000fc00c1000d8005101500b00510002d002040940410001b0010405401c000120011409402c01c400024008100021003507d00d00001e010d01500006c024403401200005402040900001200c902401880000f010102500003005241340000901c902501100000601c9055009008200000c040405000002c08505501f001300000927940000701140d000001808503c000005041403400001008500c008800000c0c504400000205140f003200000106169881d10ee0⟩
def w15 : NamedWitness := ⟨.typeQ,1,[3,7,11],[3,3,3,3],164874,[1200,468,312,312,0,0,0,98,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 17 186 0 0x2883f00031167e1f00031164b7f0002806415f0002805953f00028158b1f0002814a23f0009c04981f0009c06c4c54002806baa540028264b45400280641254002825950540074258ae5400740623050002806c4c07002816baa07002816880070031167de0700311423d3900261403c37004e4403577004e469c467002825e6081040ea5ccb00001025c2900001025b8700014815ae5000148040270800e8118ff000074040440461740003a01017b200088454cc0005ec1017b2005ec4524400008814fbc00114014d340011401366c000040533e40000409315c00052052ed4000520901102001d04273c0001d0101411092d0000b70409208180c00034051584000c60112fc0011409107400114096a68c00a5c50074400c9044c08c000a014bf6c00480500745008e8408f4c00c64108e2c005981065ac01078103e4c01314103d2c00768503ce4006195014ac007681014640061810203c0023486a51e003a615b2150026c14bf1e0068814bf090038a14bf030026411e6150026c90f3090020490f30300264908dde00565508dc90031090654900310903cde00228903cc3007481014430074950c2350006a80cb1440009c072454065506a5024088890153a12fc0904e1952fc010237443cc030033443cc0102371409a1408dc240138508dc0c026d506540c026c903cc2415b8903cc04070090144040700901291c01389066c5000639122e440009101134453874056f40000810e85240001500e8440000d014b440abc8015211a940002af040f6080153112fc000359040f0082d90000bc0103a8203cc0004dc04069c408dc0007041008b200a60406540001141006b500a3c805100007805041f200e34403cc000d90100b6200a20004240402c48054d10051000512040288000e304021c000e35400d80014e04006c0014e441dcd4105540006303d4904003f00408140ae1003dc10002d004020404bd400d610001b0053a04001200075c4003d40caa100009004ec0431014024a41209480001e138c01000150030010000f020c8100af500003000d544018740346200002408c50404e100000602028109a8200000c0a980426cd40000241d15100001802751047b2000005004f140000300df54058500000080b78901125000a500619200000100a115e1e88bb4a1084700⟩
def w16 : NamedWitness := ⟨.typeQ,1,[3,7,14],[3,3,3,3],1088,[4,8,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 382 0 0x24f780011322ac000898ece00044c62300022663820010a021227400010313970010589c700042c4e140041570ee0010ab865000855c17800428fbdc002140420fb94002047d5e0020af555c00897aaab0084bd54b00225e9d380112b895c01095c4ab0044ae24e00225712580212b826c01093deae00849ef5580224f7a5801127b69c00891f8ae00848fc55802247e27001123f12c01091f5360084bccd50060428ea800aab892480895c4908044ae1712022570b8201127bd2480893dce240448fc49202247db890112f331c828501281471c81050084e404abcc102062428881012a0840006b1051a9f78001054d3400042897e00020441d0001020221ea380010a0221e9cc0020af36c00085799b00044b543000415a9ac0020a022170b80020a04200422e098002040442dc60002140442db88002140822dab0002040442d9d80041532480010a98ee000814c5c00042a62080020530980040a9816002053dce00082808801087b66000813cf6000429e6d800224b7180020a5b560010501103edc00105021002107d4c0010202207b300010a02207ac40010a02207a580020a3cf6001890fd20004287db8002043e70001021f02000810f660010287a580081410080011207ce00089017a0004480af800225e66300102d4a4800c55b38c0082ad936002056c890008a97ed802854bf2401a296c92005040420f37e0040479ad0020a3cc4800450f3b40040879b6006043cc90058211e9800950528c00c081f26002040f390050a028c80285012000082808dc002140c2008280020404020030a01ef0010100f0c004a8042600454013b0042a008280295003cc00c2801d40060400e10060a004c802950021c008a800fc00604007500602d4a0600c15b2090100ad901803252fc24060297e0603c93cc21003096c81804247985400923cc1e00491e609008087987804043cc2405921e60603c90a21e006a846ef00124195240112079bc005503cc3004480a218022404aa00112025440089011001e90008100f450040807a10042403cfc011201446008900873004a801b78045400d8c04120037e0115001b3010a881405a000354048d000bd010a8005b81354001bc082a000ae021500051014a80025813540010800aa0006601950002d018a80015007540009c0e2ad4a0480896a500404481085b2024042ad900603156c801020a97e0482894bf014044a5f80601252fc01050a5b20080891e600c0648f300204143cc05010a1e60180490f3004142846e1204541950302120a204809503cc2410481e60404240f3010112028808095010e1c044805112022400d89010a006c28089003604044800d8a0224006c101121e503c8058c0018e47c28005a40354002d103aa000d881550004840aa800132075400095032a00049815500024818a80012211542ca031000020410680007a075400025032a0000e805500006412a80002a07540001100aa00007805500003808a80001a0d5404253880002040c402046a50000c080885b20000428208050897e00020102100910b640002823cc000085049007103cc0004020620237000202042019500030a025010401040510000408094041008100f3000402025014401440004041c401840144000c0808800d800082808400bd000808088040801440010102100610021c00202041001b000202022004200288004040c401840036000808108040800360010104280e40286000c6087140820007e0140400360020a02500480484000b402408114000900042821401181010001b0070206500420002400e040ca08040002402c0831404a00003c020d0001b0084808c01100002a020102200820000480202024034400007804040ba00500000c014481540b1000012018100a80440444000030020408a0808000030240829406200231a840000125e1400007010a044008400000c081408801080000141c28094000010042808800000c1428110031000001040508100000084050128c1207225380⟩
def w17 : NamedWitness := ⟨.typeQ,1,[3,7,15],[3,3,3,3],108196,[1356,334,130,130,0,260,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 16 140 0 0x19505400824b15ca801049288150020924bf2a004105a94810d344801c21ccb0000822804111c29000038080822006188c7f800082040a290c2e80008214082100618454cc0006f8201748030c2292200061814fbc001370a9a680026e04d9b0000ba299f200017450104400c3109cf000104081452092d000104081c710603000344080df205610005140897e0009b891074001370297ff800df152fed000022a5fb600bc250f3fc006f8a1e7680001043cdb000010827721a9478066a0a5f8f0120c94bf09013dd23cc2a02c9240f3780082a80a2f001749116aa032840006a80d7e08005b803235000330004aa0004e07415410d10d4a0483e61419f1097e048570143cc030129281e6120f40901442406f92021c3801c2445aa80031c88b5440009905a9a800122085952596a0001020f3d100005420cea000068328540c310013446a5000164020518801d6225f8000ebc101f7400a110b640005fd081992009f881e6000308042370002d44832a0005a89051000116920be4805a8201e600084810288001169205a88053a200a2000f60107d6a0650414f788003182c0a04003f00ace2848910002d0102c082f05006688000d8095b0400120027608c841000090157808e5e500007801d088000d801e5500015006612020900a624000078043010000c00846a0b5740aa8400004801b810000602012a01694027680b59200000c08300896c5025ba000004ae9414042a80000300a1140a22002e880000141ab8a01ab400000c15c8a021540742400000404b0501fea016120000010c442fd8321152890b0c0⟩
def w18 : NamedWitness := ⟨.typeQ,1,[3,10,10],[3,3,3,3],8508,[24,36,24,24,0,0,0,0,0,12,0,0,0,0,0,0,0,0,0],unpack 13 504 0 0x860d00018985f200018567ad0001896792000189494d00018949320001852aed0001852ad200018198e5000311009103210000c0431fe00060431ec00091406040aa4c001810801c000c50c8e800609015202a378009041fab800304084c052aa0044100f2a0061100bca004910086a007910e581001890e580c01890e3d1001890e3d0c01890e072001850dd12001850d141001850d140c01850cf91001850cf90c01857998e400d15b38e402510a38e406850126e000d100f0e4049100bae406110084e40611004ee4061179820400d15b220402510a2204090903ce04008d012b0000d100da04049100a4040611006e0405510038040611001ac411916e1c00018154cc0000c14fbc00054512fc0004817aa90001897a8e00018500c21e9cc000c05712400062570b8000614030800c11704c000c056e30000c456dc4000c1403105b560001815b3b0004914c260004914c0b0004813de90001893dce0001850062001843db30003011f890001891f6e00018500c2003041f530003011ecc0003111eb1000309006407a58000c0479ec0012443d980012243d2c001204396000121438f4001214345000122433e4001224252000139424b40004a42448001fa423dc001c9423040006042298000604222c000c241d1c0015241b000021141a940021241a28001b2419bc001b2416c8000914165c000c04151800121414ac000f14114c00030410e0000f2410080027140f9c0024240af80003040a8c00032406c0001e240654001e240608017a000301015f0009095b26c001914bf6c001914bf24002510f36c001910f324002510cba0001010cb1000a810b6ac004810023023d30018141974001804196b0012140e840528c008810516c003850512400901054100f93002c040f5d0006340f4b0008040f39004e140a3b0018140573000c34052b0036140522000c340519004e040480000644045c000344025001050004850102c004f100c40040200061403f9000f4403f0000f4403e700154403de000f4403d500154403c3002a440f1000bac0030500a44003110089400311030400213000c1400d0005e80018500558001910053400191004ec01451004c8000d10045c00551004380019100414006d1003cc00551003a80031100384009d10033c0031100318000d1002ac001f1002880019100264006d10021c003d1001f800311001d4009d16a51e000d15b209001914bf09001914bf03002510f309001910f303002510ded8001090022037b30024042d92401624060c08dde007010654c0078106549007010511e0160905109003890510300781024200f37805c040f33c006240f324008040f30c048040a224028240a20c0060405178006340512403a040511800c040510c0483404aa00064404a700034404a6400344031000f480030100f45005510064003d080122403cfc00f44019000c2003cf00060403ce40184403cd800c4403ccc00c440367802a440f1000a3e0030900a290025100a23000d100873000d10304001b7800c2400d000522004890051f00191005160025100513000d100381000d10037e01391003750049100372001910036f006d1003690079100366002510036300791001d1000d1001ce000d1001c500251001c200191001bf006d1001b900491001b600251001b30079103040006a8084340063c00c44002dc00444001bc006440010800c44000cc00244000b4004440009c01645e600902145a9409018456c809033456c80300f452fc0902d452fc03003452fc0100c4479803009443cc02003443cc0100c4437b040082437b0300a1432a040081432a0300a2423709028241950401e141950302c14144090181414401014240f3090382400cc03cc1400c903cc0c0385006300f30202a240f301044240a203014240a201012140510900e2405105002240510401a140510303a240510203214051010442404a4a0064404a480062401900062004a4700c1404a4500644030801290c030501290400d1010e2c0305010e200185006400308010e1c0185010e14019100c200438300c14043810034403609012440288b006440288a006440288901e4402885006440288100944021cb00644021ca00644021c500644021c100944031000c2001b0900614019000362c06050064000d8a0182400d8902144019000361c0185003614049100360c031100360800d10124000d81006140310001b2c0305006400188001b28048500640006c700614006c501244006c300c44006c2003440490001b0401850425033900603000639126140063200644002d200644002d100c44001b900c34001b1002440012300644000990044400093002440009201044000910164410940d84000081060340007900a440003e008440003d014440002d00c3400025008440001500e4400011002440000f006440000e014440000d020440490a710000181012425f80000604085000631a9400006140d904bf000018101b40b640000c043cc000334400880161023700012040688065400040502c2014400028140f8803e100f30000e040b080288000a0504a200510004014036000094401300032002f4000614079000a20001810087000851006c0003d100c20014400121408500062000d80006040790001b000489024502b90096307e040018c12c010065008900016800481004400051000c140190000fc006cd000d800291034400604000b40018102450030c02a10001b001804031400a400012002a14091402e400009004214019402240000840120409140ae4000078096340006c008440310000150048d00012002910000f00f9102450060c01220000240180406900000600189024500c90024200000c012040614008400000b006140614008400000a006241f94048400f0c000024ea05004400000700c1400006024440c100000140185018500308000010030501e50078800000c0785012500a90018200000200614061402c400608000004090500c5261082dc114a00⟩
def w19 : NamedWitness := ⟨.typeQ,1,[3,10,11],[3,3,3,3],3078,[12,12,12,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 11 396 0 0x799aa003456cea800d10a3aa00c0403ca800d10086a003443b10700c90ec40c03243aa4700c90ea90c03243960700c90e580c032438f4700c90e3d0c0325e663901915b38e4064428e39048579820403456c88101914bf204034428881078908de0402240290100d100380403453ef0003014d34000624c57000189180c0006244bf0004891074000625e9cc0018101885c130006056e30001915b710006456d58001855b3b0006453098003114c0b000c44f6cc0018101881f530006047b30001911eb10006447a58001851e7b0006443d98003110f4b000c442b08000c9091200091423dc0024500c800c408c1000304032022980018500c8088b0006141d1c0018106c00006141a9400185068a00060419bc0018505b2000624165c000c1054600030414ac000c5046e000614114c000c50402000f140f9c003c501b0000614065400185017a000c04057c003057998c00645a9a3001915b38c006456c9b001914c08c006452fdb000d14bf2400944799b000d10f3240094432c4006050caec0081423d30028108e0800604237900801065d001604196b006010658800e141959006850512401a040f930048103d74004040f4b0040103d08016040f3901201028ec00a040a2900301014d000a04052b009050148801a04051900f8501170003440414001810102c003440402000d100fe40064403f00019100f9c0064403de0019100f540064403c3001f100bac004c402b5000d100a44006440249000d100894006440213002b100708003440156000d1004ec007c4010500311003cc0034400ea001910038400f440099003110021c00344007e00191001d400f452fc7800d14bf03006443cc0c01910decc00604122023778008108dc300e241953003090654900e24195180209065430082414478078905109004041440c038103cde034240f324018903cc6002240f30c0a090288900c040517802010144f004240512406810144600e240510c09890129c0062403d20018900f450064403d0800d100f3f0064403cf0019100f390064403cd8019100f330064403678031100a3e01544028bc00d100a2300644021fc00d1008730064401b780491006c6003440145800d10037e01b4400dbc0311003690034400d9801910036300f440073800d1001bf00c44006e400d1001b600644006cc03d106141210001aa01e34006540191000bd00444002dc03110008a00644001ec01110006f00a440012c02110004200c44000e401110003300e44000b403110002a004440009c06917980240f45a940905515b202418456c80300d14bf0241e452fc0102511e600c03443cc0102510ca810021432a03010508dc2406241950901090654100a24195030489051024062414401018503cc2416240f302050503cc041a140a203020902880406140510901850144100614051030509014408121405101060501291c034404a4300d101290403440438700d1010e0c06140438100d100d82409440288903d100a20803440288101910087080344021c10191006c24094400d8a00d10036240f4400d8500d1003608034400d810251001b280344006c900d1001b140344006c200d1001b0409441850544000639018d0018dc0244006330191000b640244002d20091000b440a44001b900910006c4024400123009100048404440009901910002540a440009301910002480a4400091051107941b10060c00020412240007a009100012c02440004500910000f802440003d01910000b402440001b011100004404440000f009100003806440000d02910190030897e000060406400c21a940003010310030801844bf0000c040c400620b640001810490018801840f300006040a2023700020500880284065400060412201440004850688068403cc00080410200a200050508880144001a1403600019100d000bd0006140f400288001810310018800870006140340062001b00018500d0018800510006140c400620061000d800181031001880184001b000604245042401b313e10006304e010016801244005100111018c0484000fc0120400360041108900184000b400c0406500a401810001b003010004801a4428401810000900181031410900001e030340006c011104880001500c04000480111049004880000f00c04065002401e2000024030101940000600a44065018400000c078900002c02440000a02110f140790060c0000259814000070185000018104400005059101940000100c24024012200000303050610000008061418401220000010185e34831848880⟩
def w20 : NamedWitness := ⟨.typeQ,1,[3,10,14],[3,3,3,3],121353,[332,720,332,332,0,0,0,0,0,86,0,0,0,0,0,0,0,0,0,0],unpack 16 509 0 0x298885f20000e0b0b0c0001c0615ac000382801c119e480014c0b09180003495e9b00006920070849320005302918c0001c0522ac00038280a620ab480003809231800034921db0000693125300088140a608f544800a60405308f4ef00036040a608b884800540570dc001102ae1940003c55c20800148ab838000361405b88b82f000f804f789000a8280a610f6de0006c0814c107e09000a808fbb80022051f72800078a004441f608000c023eb8000360405b883eaf000f804059881908000a6042a930014c2d4024001509a803c004512f5556005425712ac014c4ae24b0025495c136004a927bd56014c247e2ac014c48fc4b0025491f536004a92f335400533403ca8014c8ae2492029895c4908053127bd2480a6247e249014c48fc484029890e58100158a1cb01802b1438f4400562871e8600ac90d14100158a1a281802b1433e4400562867c8600ac503b124004d202990014c63ccc72029850a38e40531a024dc003d9402eb900d12808f4002139029828027720195179820406122053105b220400e1203e4c0a220413f92025600068a404aa9005e480520202991003804053120d694059a8000d621000d4fbc0008802f51c000c2140eb10f4e60005415e6d8001664bccd8002cc16a860008182d4d6001030570b800184281842005308b826000a6056e300027a48097216dc40014c280c42004a88b6ac000a60405990029845b3b00053029924000410531dc000820a62e00010494c410002082984c0024f25302c0049e29ee7000308500704014c10f6cc0014c09e7b0002cc93cdb00059925b8c0010324b6ac0020628fb700030850308400a6107d4c0014c08f660004f491eb10009e9203108012a20f4b000298103e440f3d80003450fd200020821f6e00041043e7000082487c080010450f6600127921e960024f243960001022871e80020450d14000409219f200081142cb8000d84858980025c90a56000158a12900002b142448002982847b8002f0508c10000792114c0007b14222c0014c483a3800078506c00003a0a0d4a00074141a28001c02833780038050546000158a0804001a2140f9c00224080bd0004485015f0008902f33180161b56ce3001c16a5fb6006e0d4bf24008d9a1e6d800cb343cc9002366865880013c50a38c00875a11e98015d84197400138680971014a3005b50828b60039c10512400e20207c9802f1940f4b00178081e72013201028ec00ba8a05148002504053d0007c680a5600ba4d0148800c082028c804c8040480002632808dc0034250504200828001b610102c008b8a01ed002ee2008040050a100fe400b80a01f80018a1403de0039a0805d6001c0500a44003d4a01128007ac40876003e840084c005a0200ee80090440171001a32802ac00002505ab8002760015450045c00dd8a008700117940105009582801e600e665003a8013202007080526c400ab003762801440045e50026402560a00438035814007e004c8883c0900075002cc0a5f818022810f3030045221bd9800160428878014c682c3300531011bbc007a041953002424832a4802d0d0511e0276920a21200dd341440c01f808338a00f3780925081e67802f8d03cc90059020fccc03cc300068207c8c02889002a920289e007734051240630080a23003f0d014430200020944800f4800178201e8a00bb0404ae001e8401ab2403cfc012088079e007b0900f3600a31201e660035a40367802ee88051f01106900a230025d2010e6004ba40452000dbc02172401b480105480291004f690051f000a9200a2c00432400df80a0a4801ba80286102d08001b90001e90036f018512006d2013c2400d9802368801b180d569001c5004e8200384016fa4006fc06144800dc802049001b6008da2003660355a407ca807c90001aa058c9a0031e001eb4002f400f968005b8041710007500461a000de02c9b400108045968001980554d0002d0143a2000540155440009c09896ad901207c895b200c0279297e0482cfc52fc01033828f3006013c90f30040ce0a1440480f93409d1811b848024141e60301402832a0804a4906540c0e78a0126c00354028812062c505100402712079848366240f3050056481e6040520503cc0414b0a051018062140a201005a480a20802b8501440c1128a0288101691405101052c480949000f69010e2c0480a021c40068940438701ec4808706005c9014c800511204aa900a20405312010e080a62401b090109880288c0298500362801222006c48217c400d8700564801b0c00ac900361407e22006c1806d2400d8200564801b0206889001b280122200364806c14006c600568800d8a03f11001b08015a20036081a2444a628249d00018e43a59a001698174b4002d105c8880036209bd100048c0cca2000908262c40009904ef880012a0548d00024c156e20004902124407be00004884da3426f283701008386000102924490001e4007e200025804b4400045006c880007a065f100009403de20000d809344000190136680002a00eb10000440331a000070078440000d041f88002129c40001920819c225f80002420811a4015a90d4a0001af056c800008288199401a55097e00028c841bf10031042d900009e023cc00004104044a00fa8802d42079800064c1038c4046e0006145021c4010e1019500025e0828820127880a2000091041bf900dd4403cc000e7020c4c802880012a8a11a0806ce200a20003cc101a2800a9a003600007b080504008110017a00066040702006c280105200510004f4101888021d2004b88010e000d804015a005b88005c2003600025c1042a40028800124101c0802732002508006c0015904028200836801fd2000d80066810735a0635c02f75800318362604102a8002d001570400a6816284000fc013742001b000b4440f7a018384000b40211020012003a114076a80106c11bc200036017e4100d4a008e400012010382822d40599880004806bb0400084001e082d050511a016f8c0001e1498120012c035040000a80c44100012005de20ab50050640000780b98102cca00bb300f4900001202c0040b3280000c016a440b32809990095e40000180a94100a4a00001401591067ca0524400f65800004d22814015a000acc00001c0280a0000302c344128200a98800001402e8a000020248140531806d8800000c0b18a08110072a400000405485044a80559200000102d22d4ada22d90984f40⟩
def w21 : NamedWitness := ⟨.typeQ,1,[3,10,15],[3,3,3,3],896,[4,6,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 405 0 0x85f2000496792000494932000492ad2000497aa2400c55c42401055c1c000415c17801013de2400c51f82401051f5c000411f57801010c8400045a80420049a803600495c4ab00495c49600491f8ab00491f896004979820409101416c88103252fc81012428881082402901024400e010244114001ac410d4fbc001014d340008112fc001011074000817a8e000457a73001096a86000816a6b000815c2e000450521704c001156e30003240485b710008103216d58001156cec0042532480010531dc00105317000115310400105309800605302c00604f73800114f6cc00424b71800204b6ac002047db8001141481f53000451ecc000c901207ac4002040c81e96000451e7b001010fd2000410fb7000410f9c000410f81000410f66001810f4b001810b2e000450b130004509120008908f70004108a600049088b00049068a00041066f0004505460004904020010503e7000c9017a000c9015f000c14bf6c00d14bf2402c50f36c00d10f32402d10cb1000a108e0800a508de40125065d00085065ac00850656400650512400e103d74002103d2c01e503d08024103ce40501028ec0121028a400c1014ac02450148801810146404250120000c5011b800c50210041400404040b00104050061004020010403f90040403f00030403de00504029a00104029100304022e0010402250030401dd00104017100104010e00204010500b1400f30064400ea0060400e100e4400a200204009900b04008700614007e00614007500e440486a51e00414bf1e01494bf0300c90f30300c10decc004908dde014908dc300490654c00a90654900a90654600890654300410511e028905109004105103008103cde048903cc9004103cc6004908a00f30c02840a22404840512406840511803240510c0b0403d20042403d1401040d000f42008900f3f00c900f3c010900f3600c900f3300c100d9e00d100a3e02c900a2f008900a2301090087f0081008730109054001b78012401b48022401488020400df80c2400dc8034400dbc094400d98032400d8c0b24007380204007080324006fc0924006d80324006cc0b44214084038c001aa0a01000bd0151000b703110008a00910007b01510007500510007200310006f03910005100b10004b02510004203b10003303d10002d03910002a01f10002706d17980241516a502420904416c80907256c80302252fc090e252fc0106147980302143cc0106442370901141e60301a41950404a41950306a41950101941440901a41440101140f30906940f30207140f30108140a20302a40a20103a405103042405102039405101071404387042404383021409000a2240c900a20808900a204089008708089008704089006c24051034000d89032400d85022400d82022400d810424006c90114006c50244006c20224006c104442140c400063908340036100c4002d90344002d302c4002d20244002d10a44001b900c4001b108440012503440012303c4001210944000990bc4000950a440009309c4000920c440009116443142440000810a340004b01c40004500c40003e01440003d04440002d00c40002501440001b02440001901440001101c40000f00c40000e02c40000d05c409007225f800010409008200846a50001415b20000c9034028805112fc00050409007200c42d90000c11e6000045034024806103cc0003042370008240e803901950001041e806101440000842a809100f30003841a80288001e50b202640144000a1024003600032408800bd000c10240188021002880030409006200c40087000810140108011001b00010414800510008103401c8011000d8004040900620104001b000c108503100b30006304d04005a00804184000fc04c107c00036001141701410002d01404002400f140f01910001b012042100e10001200b042302310000901804194184034c0001e20890001b003101301080001501c100012009105c03080000f01c101503080000901c101500f0022000018020417016200000c05040000a02c43d40b4010c000025a050120000070114000060844250000014109000010185014018800000c105094018800000808506c04480000040850252b48b212200⟩
def w22 : NamedWitness := ⟨.typeQ,1,[3,11,11],[3,3,3,3],234126,[1524,606,606,606,0,0,0,252,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 17 166 0 0x2883f000c914018049f87c001a410066124b7f0006304000c49057c003181654fc004b050066118b1f000c606c4c5400c90401988aea950018c192d1500324100c62241254000305950540003258ae54000324a2054012f2497e54012f0423da801f20401a48b1301c0180500c622baa0700031403188a2001c000c59f781c0324500f0dc025f100d5dc025f10084dc025f10069dc025f100d9fc025f100befc025f1006dfc025f10052fc025f16e1c0000d896b940000d8101922001a4463fc000198100cc2185d0001951407e0454cc00041410246214910000b7053ef00042c1534d00042c04c5700003614bb500003614019880195109cf0000660492d000261146030002fd045610002fd144bf00042c1441d00042c256cbf000d505302300066452fc90020bc479bf000d5043cc90020bc423d3006db14196b0068514195900088140f93004da140f39002de04052b00350040519002de056c85400ff252fc780066452fc0c025e447985400ff043cc0c025e440e4c808dde013441065490071c103cde00abc903cc30119010144900280101443011901001aa04291100027015f914bf0240ab1108dc241344906540c0acc50510240210903cc242148903cc040b605014424011c90144040b60901291c04bc900332004a43007e1404387012f140438300b1140063919bf440009101d6440008119bf440e10803ae11a940002af0411e88047a112fc00047a040d2c8034b10b6400034b04168080645103cc000189040624408dc00075c10654000d80101af20144000442141734803a2100f30004d4040a20005f10407ec8040610051000842040288000eec4021c000eec400d80014744006c00147441a11418724000630438c14003f00555041a150000b4007e01071110001b004fe0400120018844106500c27100009003cf041a1140001e061c910001501554103f2400003c09b104000240c0f04000180188440e5100c27200000c055e04207d40d71416f3880000256f38500001803ad10000140acd100f02000003013e140000203294407e1007fe200000100ed16864485e051397800⟩
def w23 : NamedWitness := ⟨.typeQ,1,[3,11,14],[3,3,3,3],1130,[4,8,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 403 0 0x85f2000896792000894932000892ad20008998e5000810212638200206635e0020661660020624a600215ea8900215ea4a00215e9de002040845c4240081021170dc0020570ca002157070002140845c17800813de2400853dd2800813db78008102107e09002040841f77000811f72800851f5c0008502107d5e002040840c8400081a804800897aaab00895c4ab00895c49600895c13600893deab00891f8ab00891f89600891f5360089799aa00510a3aa00810106e0081024003ca80205eaa490225712490225712420224f7a4902247e24902247e2420225e6639024428e390814021390245e608102456c881024428881062404aa904243140640006b108353ef00050534d0004244bf00052441d000405ea38002240880211e9cc00205e6d800225e66c00225aa1800425a9ac0040570b8002241080211704c002056e30004240885b710008502200845b560008102200845b3b000814c92000814c77000814c5c000814c41000894c26002014c0b002013dce0008902200843db3000813cf6000893cdb000892dc6001092dab001091f6e0008904200841f53000811ecc001091eb10010902200841e96000811e7b001890fd2000810fb7000810f9c000890f81000810f66002010f4b002010b2e000890b130008909120010508f70010508a600089088b00089068a00085066f0008504020010903e700105017a00101015f001016a52400814bf6c01814bf2402812d92400810f36c01910f324028508de40081065d000850528c010505124010103e4c008103d08002103ce40385028ec0121028a40021014ac02050148801050146403850120001850240046e00204041400a04040b0020410401008018100fe4008100fc0010100f78010100a4401010089401010084c0111004ec01110045c0111004380101004140311003cc0205003a80181003840405002ac01110028801050026403010021c0211001f80181001d404057981e00915b21e00915b20900814bf0301811e60900410f30301810decc010908dde01810654c006103cde00a903cc900a103cc6010103cc30381028890081014490189014460101014430381022003d20040411000f42008900f3c018900f360109006de0089006d200890052200810037201090036f0211003660109003630209001c20109001bf0209001b60109001b302090b50590001aa070d0018f0091000ff00b1000bd02b1000ba0191000b703d10007500b10006f03910005101710004b01910003303110002d04710002a03510002707516a50240895b20241895b200c0854bf0242094bf0041851e600c0850f300418508dc2402507980c0650654100a906540c18505100406503cc2416903cc0816503cc041e902880c06502880406501440c1650144081650144041e50240028890224028820224021c2022400d89064400d85022400d82022400d810244006c50224006c20224006c102446142040006391634002d302c4002d201c4002d10744001b106c40012302c40012105440009904c40009503c4000930544000920844000910ec41941e4008c0002054090001ec0910000f411100007407100006c0710000640b10000440d10000380910000341d102429c40002041880611a940006056c80002440900a201844bf00018101402880310b640004047980002240900e201040f300010104202370006141a40654000e10620144000a142080c900f300058418808900a20001842880c9005100038409000d800109024002f400424090062008400a20010102401880210021c00404108021001b0002041880051000810240188021000d8006040900820084001b0010106503901030006307f14184000fc0481000d800910640344000b4044103500024007147840006c048104c024400048028108407440002405410a50590063000078a80428800015028106400004806240f019200003c0e040003002240541120000240c040f00f200001806040f025200000c0c042940c4010c00002650900c0000070124000060844230000014149000010189062000003061421007200000203142100c20000010416e48f412d00⟩
def w24 : NamedWitness := ⟨.typeQ,1,[3,11,15],[3,3,3,3],11438,[122,38,26,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 13 156 0 0x1953f0006158b1f000604a20540062497e540062423da8006042378102924006b1071440308732c00014570a40004496e1c000a896b94000a8101220030463fc000301004200484617400050101f2007c454cc00074101f2007c452440007414fbc001d094d34001d0100520d9b0000c14cf90001114c570002a14bb50002a240308012109cf0000c0404880121092d0000604094801110603000250408841584000e4112fc001d091074001d094bf6c005854bf24003410f36c005910f3240035108e2c00b85065ac00b850516c002c103d2c00e4103ce401681028ec002c1014ac00e4501464016814bf1e0030103820237780580405c808dc90030108dc300b8906549008c10654300b89018200f378054040f32402e040f30c088040512402e240510c0880410d4001aa02191000b700e7100027024714bf0240e490a200c038908dc24100908dc0c030907980c038906540c0309051024078903cc24238503cc040ec501442407090144040ec50bd5035d00018e4608500026409510002440ff10aa50000811a74400015002440000d00d4401c804711a9400049040408053112fc0005b0412442d90001381067103cc00057040e8808dc000881065400170105c20144000121417c8054100f30004e040a20006e040a88058100510007f040288001624021c00164400d8001c24006c001c4415940a740bc440018c17b01000fc0324505110002d013c042b440006c047410004801a81122100009016c04179416a4000078517040005406d2433480000f019010155013880000901981119200000c074041fd400002428d100001808c90000141cc500000c0c8505a200000202514041403820000010871740c894e106940⟩
def w25 : NamedWitness := ⟨.typeQ,1,[3,14,14],[3,3,3,3],284668,[978,2028,978,978,0,34,0,0,0,110,0,0,0,0,0,0,0,0,0,0,0],unpack 18 414 0 0x85860000260c2b58000132523180000982915600004c57aa24000fa2ae212003e51570dc000e18ab86500102c55c1c0000d02ae0bc0062914f7890012a8a3f04800f9451f770003a828fb940000f147d700003c8a3eaf0008b457aaab00b2e4bd54b001fa25e9cd8002a92b895600f9495c49c003d64ae24b001c125704f0000892b826c008e893deab003ac49ef4b001a5247e2ac0120123f1380076891f896007ca48fa9b0045e240406801a482b8924800cc95c2e24006629ef49201e924f7a42002a927b9c4807a453dce0800aa28fc49201d8247e24200ec123edc48076051f6e0803b02872c0800371439603001b921c7a2000dc90e3d0c006e4868a0800372434503001b8a19f22000dc50cf90c006e4bccc7201e93428e3900f49a0175c8003c50084e4051c280277200fe15e608100f49a14440807a4d012a4403ce480520201f62401b8102af120070081a4c903d22807a440006b103d21a007d21e9cc002cb8af36c0007e85799b0003f42b54300037505a9ac001ba8203e52007ca22e0980003304038642dc60001eb1403d640007845b7100034a08102c85b5600038228070485b3b0008162a6490001680531dc000b40298b800051814c4100028c2a61300074705302c003a38202552003ac21ed98001e904034a21e7b00005504f36c000fd0a5b8c000dd452dab0006ea080f9480120083ea6000760100ea103d98000768500da103d620007e8500079003e5107a58000ec0203bf20006a20f3d8001d8043f48000b4021f6e0005a050f9c00028c287c0800146143d98003a38a1e96001d1c50e580000c22871e800220243450000308a19f20008809091200022e28201000366140f9c000d38a02f400069c5015f00034e2bccc6003f6356ce3002651a98118008b814bf6c005726a5f920070e3479bf000261a1e6d800ae4d0f32400e1c6832e80018704083460294600096040f93001450a079c80250c5014ac00622280a3200943040d22200828001e904040b0004f820201002038500fe4002f80807e0005181403de001ad0a0175800080500894002c22804260073e14017a000a98a00b880087c500558000e62802760060c140117004c10a00870007a4100414018262801e6009131400ea002760a0aca1000e1000d60200558008c4500288003d228013200ab2140087002c982003f0013b05045208003a800f4817981e007ec6ad90f00362352fc2402b89a97e0601570d0f3090077e6879818055c3414478020412079bc00a28903cc301286480a2480232340510c04a19a0255000480903d89001e90007a4100f420147648079f802dd2403cf000341201e6c012ec900a3e0025a4805118033c24021cc019e0200dbc005b89005220035848028f801ac240144c00b412006fc01934900375009574801b9004162400dbc060992006d20117890036600c9a481d1c800363010d60800e2801922400708020b120037e0304c9001b9005640800db0064d24006cc07d91203d25007a48000d5013aa340063c054e5a0017a02304d000b701e0a68003d802c134001d404385a000e400aaad0006f0273e680028807b7b40012c06201a0008402a72d00033013ac6800168147034000a804021a0004e07e7ad5b20240bba4ad90060207152fc0902978a97e00815bc51e600c048c2879802056f1423709001c8a0ca820112c906540c0bd028288120405340f30903d8920798100278503cc04052c280d90c01440c0038280a20202961403d2400511203d01402885002f0a01440801b0900871400bc4804382006c2401b0901680a004a2000d8902ef8a006c38043c9003614056a2801b0602571400d82001b920095a000d810116ca003638043c9001b14056a4800d8601fe24006c2001b8a0036080b0c50bb3a819c2402a4e6000c725cd014002d201435a00168818c0d0006c406476800246007b3400121025cda0004c81b2ad0002540b296800126052e340009205c79a03215000091075c1a176750338480001021527340003f014eda0001f00494d0000f40ee2680004a075c340001b018c5a0000c817ead00005404ee680001e0237340000e024c9a0000682fd4da71000065a2cbf000032d040de640167c46a5000083c0ad9000016824153a4021bc44bf00006e008215880221085b2000106011e600002d048333c80301881e60000ea81009b980409202370002048a002030019a400e8c4065400097208189c802bf880a20000e54100df98080a201014201e6000708040e5c4014400080d1415b0402edc40144000498080880800d80006802805108005288017a000ddc101e09005ee100288001b302042e200b1e20043800358040960400360002990405c2400288004680409fe4019804003600073e0810b4803b4880036000da01050ea80e394022e66000c605e16140ea260007e00881140036001fb0a05c74002c26053e44000b401656080048009ea140700607d5040006c0109a080255409ee880009001c08101a4202e7d10000900733020a1d501c7280000f0105334033aa00c66c0001501ea6080009003f60409d0805b5880000f019de080a2080000c00ec4081b31400d6181531200002407a602019d5027a840000300603040a34a009a5012fe100000604ab0104ad280bd1400be4636e148000024fd6a280000e028a2409428024b08000018045a2819ad00455900000281b9c50064a8000020164c5002c9803c1200000303f60a003f50083c802e6c800000813ae2800fd401c0201480200000103c98aa10720816225d2e00⟩
def w26 : NamedWitness := ⟨.typeQ,1,[3,14,15],[3,3,3,3],4788,[24,42,24,24,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 369 0 0xf544801e15ea4a00062bd3bc000c55c42400f0ab86e00061570ca00242ae0e0000c55c17800d8a7bc4801e14f74a000629edbc000c51f82400f0a3eee0006147dca002428fae0000c51f57800d8ab895600c25712700184ae24b002491f8ab006123f13800c247e258012480867002410d141001921a2818032433e440064867c8600c9011ba4030a0109c80315e608104248037020489003804091200d40488000d62060d7a73000f12f36c000325e66c00062b5430002416a6b00048207885c1300060a01885b8c00060ab6e20012240910b6ac0009156cec00362a6130008414c0b0010827b66001e24f3d8000649e6d8000c92dc60004825b560009040f103ea6000c1403103d98000c147ac400242812207a58001228f3d8006c90f660010821e96002104345000124867c800245040200048207ce00090405e80012080af8002415b26c0128a97ed8046952fc900a3296cda001c12d92400e0a3cdf8006043cdb002428799200e410cb100138a0cba00090414490006081e960060503ce402a0202958021040522000c280a3201501036200828003010102c00902020100361403f900360807e0003c100f780108a0148800914022500122803ba00185005c400302008b800f04010e001e280610010500840801e600a85003a80138a0070805a1400ab001e280144003c1002640240a0043802a14007e004e2800ea016856a50300912b6412006252fc2404e4a5f8180e412d90f009125b206018247985405448f307809c90f30f00a821e61201b243cc0c0664832a6000610511e00a82079bc012040f318015481e6180d2902889015d202892028a405118012080a2180cc100f480151201e8a0060403d0804e48079f806c900f3c0090201e6c012040288c006080439800c1006de0151200d9e006240147c02a080289802490037e01692006ea0030400dbc0900801b4808410036600c12006c605424007140064800df81209001b9009020036c01824006cc0a848305013a00035403f34002f401b68005b829e10007b02c1a000ea01304001c808fa8acc0001bc097080025825d500042015022dd000033002820005a0ce04000a81038902500009c1620b5281201c95b2024120ab6401811156c8010242a5f8120e094bf004188a3cc01818247980103028798020c0908dc24048a0ca8201b24195030514832a0200c9051024061207984828940f302033281e6020a8502880400d20288181ca405102030480a2020a850244005112030500a214048a0144081814021c5012280438206050244001b12024500361c060a006c30032400d850364801b0603c9003604150a0036480f14006c70182800d8c00c9001b140d920036180f24006c105448305025a00031c83034002d903328005a60851000b48074a0016887814001b10c6280024a08d100048c186a0009086fc400099112880012a1ee500024c400a0004908e940009122c289f5049a01d4c00020493120001f812a40003e030480007a17950000942aa20000d821a4000190aa880002a0c4900003c0c520000704e440000d1464808225f80000e0829201b08d4a0001c056c800048482f20240897e00028040b9009042d90000e02068807220798000a0108dc0019920908065400078a10880510000c0a144805d201e60004e1072401440008450c640271005100012080c200360001e280c2002f4001e0824200a8801440012040f10078400870007820488006c000a8a060800510007820b4803c2001b000301042401b10006c003608305028a012cc0018c0c90a01900b420007e00f01000d80300a063401e80c210002d00a30800480180509aa0a110001b009a08255001a02f640004800cc20c54012813210000900dc0824502d200003c0663404a017480001500d82000240150403280af00fb400007810410000c01c820cd4003800f304610000120448416a80b5004440000300b0105aa02d40601000006069041e281210036619520000096fc280000e0489057802220000060312801501b200dc80000140f8a0188000010120a005407440000060585010a022c020500000103a140128085010840000020945048a3b12085895e40⟩
def w27 : NamedWitness := ⟨.typeQ,1,[3,15,15],[3,3,3,3],437,[8,3,1,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 87 0 0x18ff00009585d00008408854cc0004501214910002153ef00038534d0003a49cf0000a492d000094044180c000811584000c912fc000e11074000e903ce4002101464002103cc301210144301210002705814bf0240a50f300c04903cc240c90cd0006390dc43340002043710421a940004141484bf00014503200c42d900006104201040f3000061031023700008419500039414400041418806100f30001040a20004140c807100510003041540018c02d1000fc02810210002d012841e40006c04610004800411490000900f041540001e02d100015028105200003c0f842a80000903a100006004117a00000c0c042d408c0e08000024e0500001808904c000005031406800000c0c503a000002041419403400280000040e500d0e283892020⟩

end OMA.Reid.M2.CaseCheck.Kernel

namespace OMA.NB
open OMA.Reid.M2.CaseCheck
open OMA.Reid.M2.CaseCheck.Kernel (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27)
open Classical Finset Function Fin.NatCast

def leafWitnesses : List Kernel.NamedWitness := [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem bench_all : ∀ q ∈ leafWitnesses, Kernel.checkFast q (Kernel.groups 3) = true := by
  simp only [leafWitnesses, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> decide +kernel

theorem leaf_shape : (leafWitnesses.all fun q => decide (q.kind = .typeQ) && (q.special == 1) &&
    (q.floors == [3, 3, 3, 3])) = true := by decide +kernel

theorem leaf_names : leafWitnesses.map (fun q => q.names) =
    [[3,3,3],[3,3,6],[3,3,7],[3,3,10],[3,3,11],[3,3,14],[3,3,15],[3,6,6],[3,6,7],[3,6,10],[3,6,11],[3,6,14],[3,6,15],[3,7,7],[3,7,10],[3,7,11],[3,7,14],[3,7,15],[3,10,10],[3,10,11],[3,10,14],[3,10,15],[3,11,11],[3,11,14],[3,11,15],[3,14,14],[3,14,15],[3,15,15]] := by rfl

set_option synthInstance.maxSize 100000 in
theorem leaf_cover : ∀ a < 16, Nat.testBit a 1 = true → ∀ b < 16, Nat.testBit b 1 = true → ∀ c < 16, Nat.testBit c 1 = true → a ≤ b → b ≤ c → a = 3 → 
    [a, b, c] ∈ ([[3,3,3],[3,3,6],[3,3,7],[3,3,10],[3,3,11],[3,3,14],[3,3,15],[3,6,6],[3,6,7],[3,6,10],[3,6,11],[3,6,14],[3,6,15],[3,7,7],[3,7,10],[3,7,11],[3,7,14],[3,7,15],[3,10,10],[3,10,11],[3,10,14],[3,10,15],[3,11,11],[3,11,14],[3,11,15],[3,14,14],[3,14,15],[3,15,15]] : List (List ℕ)) := by decide +kernel

theorem leaf_edges : ∀ x y : Fin 5, (y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)) =
    (Kernel.edgesOf .typeQ).contains (x.1, y.1) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem leaf_main : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  unfold OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H2_R1.H2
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

theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H2_R1.H2 := OMA.NB.leaf_main
