import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-! # Named LP leaf Q3_0.2: 28 checked witnesses. -/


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

def w0 : NamedWitness := ⟨.typeQ,0,[3,3,3],[3,3,3,3],11,[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 2 2 0 0x2a30⟩
def w1 : NamedWitness := ⟨.typeQ,0,[3,3,5],[3,3,3,3],435912,[2600,1752,584,584,1340,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 18 218 0 0xb23e00005c2d91180002e06c7480016613636e000b309b08e0005984d8398002cc26bed8000170b5f360000b81af4a0005984d7978002cc26b81800166135bd6000b309a6a40001082d344800084168650000170342f20000b85a15e00005c2d0a180002e167c3000017033de20000b819ed600005c2cf5d80002e165dd000042032eb20002101926400005c0c92480002e0648b8000170324260000b818fdc00005c0c7e080002e063e9800017031f160000b8198c7c0005c2cc5660002e16265f000170312f98000b8100ff1162624009201b130f006444807f88aea92004900d754780322265a7600191031194801a6816a6aa01f600851d50009256c4c060223136260280c889aea818088c4d7540a0322269730801910b2ff1c0082856a68e401f02851c720092542888101b62a00f222c4c0000ed0b5d50000b309783c0002480b7b000026a25b870002480ad9b00000b816b940004ec0a7de0005922534d00024b0a76f8000880132a0000254498ae00037224c06000095025da8000dc8512fc00092c2883a000496069fa000042134f9a0002109016620094e11a9a3004a702001141a99a002bd82d4c880163056a590002042b52b60011e15a9520036f0ad4a4801be81016620981180281854bf90001b42a5fb600586152fd20035b0297e4802d8852da6800b18096d220058c04b664000810a5b2d80047912d94800dbc096c92006fa143ce40006d0a1e6d80161850f34800d6c08799200b620428e3000462a11e9800525500282811e5000898100282811e0800898508e980007ea84716000bd542382000b1aa11bc80023d50028280cd500089850028280cd08008985066180007ea832d6000bd541962000b1aa0cac80023d50528c00118a81f2600341540f4b0005eaa079c8004855014ac0017aa80a32001215402130006a2b4e230017009a7115000dc882df086a51e00454081b9b04bf1e0193b086f648002b54288780005aa11bbc02589508dc90029ea832a480245d40f37804cc2a01b3c00491519e428003540269110098114e204012405006320d4a0483f7855b202406d848160f006a11097e04815aa50dec0c0056a85101201385423709044e2a11b818053d506540c04f7a81e6120ac5540360900922a308c500063904d2220b685000081092022011e40041040135846a500008d00ad900001ca240e90225f8000888040ec8216c8000500047980000e50207e8103cc0003f40206931037b00031382069a1023700015a020ca80025381008f280a200009685007e2803f02012ec201e6000976040a200024b0a0c6a100510006350201440010555006c0005e2a801b00070654006c0000a2a1394500a108047d8c0018c18fe4280ba0c000fc0188428005a013ba14177c6041f040006c00734083e00c00024029c8087b9140dec200003c00920d00f6a00001e00360100003007d0a8894140f19200248317c7c400001252201400005012ca20000080fa1506f2190afa2142382701c80⟩
def w2 : NamedWitness := ⟨.typeQ,0,[3,3,7],[3,3,3,3],8,[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 2 1 0 0x54⟩
def w3 : NamedWitness := ⟨.typeQ,0,[3,3,9],[3,3,3,3],29724,[144,144,48,48,72,0,0,6,0,0,0,0,0,0,0,0,0,0,0],unpack 14 246 0 0xb08e000484d8398002426b8180012135bd600090500c1000c129a90000c0201820018253448001804060253370000c04048253298001806857800018b42860000c59ed6000062cf5d800031401844bba000300403024bac800240401824b9f000300401824b91800300648b800018324260000c18fa6000060c7c58000304030434f20000c04030434e48000c056ad0000612b532000309006085a48000601006105a120006051df40001848eec8000c055d86000602018225a760024032d3aa00601969d20030080608690d800300aceec00182403041626c0018047476000c02b67540031108f6a0210080608a5cc200902d2e60e018169730600c0a01821a430800c0ab3b840060900c1058984006051d1c200304ad9c7200c4423d390422a11bc0808490079162600000c5afec0003c2d7540003316b59000060adec00009096e1c000a80b5ca0003005533000120a9f78001e014d34000cc098ae0003014bb50001802301800048500c1025f80013851074000cc28139000c08d4d18012016a66800608b5322003045a96d000622d4a9000c116a52400788ad9c6000c45302300332203041301a000c029808800f114bfb400308a5fb60018452fd2001e2297e48015112da8c0018896d34003044b6910018225b368003112d9480060896c92003c443d23000c22030403d1a000c0a030403d11000c0a1e768006110f36c00308879a4003c443cc9002a2214718009d508f4c01c20846f2000314195900120a07c9803b4503d7400f0281e960039140f3900438a029e8015c101228029580054501464010e28078600514402445388c0027069c43000b634e21200a317981e0102882b9001810d4a3c024015b21e014a8a5f8f015c452fc0c006221e606003110dec9004808510f000954237780bd1211b920089500b100ca9200d8103f10079bc036410144900300806cf0019c4240a000d5029a469c40801c8b4e20280191a7101002d8d38806013c69c40100622f30048145105720d4a04818055b20240ea8a5f812132452fc0100c221e60080611005101bd81804850a2024072a8054808dc241e62846e0601a54195030221216b200f30900a0a01b0480671090280031c8a691078280004083d91012200482007e235280003f056c800010a201240126225f80009f04138216c8000720404e20f300001b0413e20798000b70414a2046e000030419500054020092006c20288000060407840304403cc001720814400045041a6200a2000e304028800266200d8000d310036001028800d8001244138a040900a398003182cf4105e88001f802dc1010a012f10002d00438208a10001b007f8210530000900948a00042003911a1282014006662cf480001e0b7c080007802a4400024001aa026400000c0450200005803911712823140000090199a0000280a9100000c006a8059003f180000080f0906f1905c23cc6234e00⟩
def w4 : NamedWitness := ⟨.typeQ,0,[3,3,11],[3,3,3,3],5,[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 1 1 0 0x30⟩
def w5 : NamedWitness := ⟨.typeQ,0,[3,3,13],[3,3,3,3],43248,[230,264,88,88,150,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 15 222 0 0xb1d20001b16c6dc0006c5b08e0001b16c1cc0006c5af4a0001b16bcbc0006c5ae060001b16b7ac0006c5a6a400047169a240011c5a66e0004716994c0011c5977400047065d640011c1973e00047065c8c0011c169e40001b25a7240006c52d240001b04b4240006c198d0c00471662d70011c500b0489a0c001b0626170011c100388b1312002c06c4c3c0038100388aea92002c06baa3c0038100388969d80084065a754007c1969d2001f0400e21a436000b0159dd8000e0401d20b1360007411d1d8000e2400f42232900210188ca1007c05a9aa80025100388b1301802c16c4c050038500388aea81802c16baa050038500388a5cc200841697307007c5a5cc1801f1400e21a430800b0559dc2000e1400e20b130800b051d1c2000e1400f425fe38021050075097f8dc002142378102549b1300001b16baa00006c96f600001f25b8700028c96b94000280553300005094fbc000cd1534d0001741315c0005404bb5000150512fc0005d1441d0001745016106a68c005d1402341a99a002e416a64400dc15a95b001fc56a54800d805a949005f854bfb400391403e412fdb00338500f904bf480077052fc90082c52da6800dc1402340b691002e412d96c007f14b6520036012d924017e043ced000e450f36c010c143cd2002d410f324020b1402c5028e30005c503d7400b0140f4b001dc503ce4010814053d002c0501a94014ac000d14051900420100f5400b1000f0c002c04001229c46001601a71150058040e2c1a947804fe1051d0029084bf1e00d2052fc0c001410f30300050437b2400c95017d40428808dde012804013502372400b0100ce806549000b8413c500f37804b8100d9e002c243ed501bc40006a80c44d00048a7102005814141c005421a940900d2505dd0029084bf0240a2152fc01025850f3004096140f3202370902ac508dc0c00d1419503013250480803cc24118143ed501d340006390c44d06e1406e100002043ba2404f400e511a9400023415b20000422404440009200fc112fc0003f01031442d90000fc047980001081036840f300016b0403d202370003cc506540013004144000174100b1401dc8051c403cc00115040a2000174906344014400172040288001611003600104241e1500c740006300bf4d0510c000fc02ac040bf30002d0119450be8c04c840006c01bf04394301cb1000090070010e7940e41000b0c484080001e0c520408430054200003c00ac1000090013d4004400000c074c10e7940e41000002523e2403fc0000050210d00000c013d401f4000001067490410c21a88b858487180⟩
def w6 : NamedWitness := ⟨.typeQ,0,[3,3,15],[3,3,3,3],2,[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 0 0 0 0x0⟩
def w7 : NamedWitness := ⟨.typeQ,0,[3,5,5],[3,3,3,3],27390,[168,108,36,36,24,0,0,0,36,0,0,0,0,0,0,0,0,0,0],unpack 14 304 0 0x2c88c00121363a4000789b1b70003c4d8470001e26c1cc000f135f36000909af4a0003c4d7978001e26b818000f135bd6000789a2f3000482d1510001e168a1c000f0b42bc000785a1430003c2d03580024168068000f0b3ffe0007859ed60003c2cf5d8001e1649900012032492000901922e000480c9098002404024247ee0001204024447e080012163e980012031f16000901a356000180d1a8c00120655a80006032ac200048198e50006c2cc4a0000c1661e400060a01212265f0012020121225f300120364eb000301b275200240cb4ec000c065a730009035009000d89a7b3800184d3cc4000c24024444c4a802404024444b7280240409042dfcf001205e66a80240202431a9aa80240201e54009150086a0024ad8980c01826c4c05003135d50300609aea81400c4d1000c01816880050030b3ef03006059f781400c2cbf90c00615e66390098a01e1c80b5500bae4036a804272012569c46600312d4a4083ee900da0405aa8052020125401b810092b6260000c09aea8000604d10000030167de000180b25a00003019048000180aa660000615491000030aa200000a814fbc000c02a73c000062534d0001e0a301800018115840000c08a2000006044bf0001e1223700001811074000782c4c4000132625b4001002b8920000c55c2e000064a62e00011253098001a02025107e240009023edc000dc91eb10003e2880400021243e70000e8a024125fc8001b032fdb00150597e9000240cbf24000c16230800180af33180018100c180b411a9a3002a8203b313023006c8297f2000a814bf6c01602a5fa4004a052fc9005a0a1e72000a850f36c01302879a40048343cc9005a0a023700007500f0c00e4a8031400bac015028045c0004d402130037aa00ab0001f503328009d80024500384001ea800ea000f569c46002d134e22401509a710c00240d3883000c2622c6001802f303c0018100a58d4a3c048e10351897e3c039094bf0f00744a5f86002a252fc2403e9297e0c0128d4bf030176487987803a243cc30015121e61201b090f306009068798180bb2404a88003ea01b3c01c9500a3e00cca8043b0003d401b78037aa00a2c001b50037e00d3a801b1800f54006cc007aa14450006a80361b4e2040080997e020040280a0c01710d4a0481b850121804d216c8090300a06c30008425f8120f0152fc040061a97e01825054bf0080da2a5f80206c343cc04006121e60181f050f3008076487980206c242370900daa079848199500d824048a8049400a22402448051020035401b090092a3375011480390c0018e42b828c91404520000408390d00818f30000080100e9801920060235280008a0403262d900005f040886004880260897e00025813cc000060080c0c016105b20002501006983cc0001ac10269802a20062207980009004084206f60004e040a8606540003c040a86046e00006241950002d0202450144000031a02450120600188003080798001f8102880009c08258c014400198080798003954042a0030400a20002408168800870000c2803600015540144000aaa055500364001b0001914030a0150801e0800360007810cf28042404386000c6057c14005a003d9a05430003f000302001680210d00c28000d80300d000480004a80f1005d180004801c810002100f66867940212021c30000786a502006400005402a1a0001e0210d008a80c0300002400a820000c00095003200d2300000c03c12000058048d0000280246856940ae20048300000976f92000030009501218000028318900c28000018090d000008064a80310015180ba20000010420adda22b50252bc0⟩
def w8 : NamedWitness := ⟨.typeQ,0,[3,5,7],[3,3,3,3],245796,[1716,900,300,300,804,0,0,0,270,0,0,0,0,0,0,0,0,0,0,0],unpack 18 178 0 0x28bcc0004e0a0096228a88000888a00962000f625143800096068578000d38b428600069c5a06b0001382802588a01a0002222802588003d893ffe00025819ed600034e2cf5d8001a71658c00003d832c2a0001ec1004b1124c8000018100031124920002581922e0001380c90980009c04000c447ee00009604000c247e0800096063e980004e031f160002701012c09441b00012c1a20b40041a28096049f858000960cfc1a0020d1655a8001068331ca00048c598940002042cc3c800102140012244cbe0011a040012244be60011a04011a444c4a800960625b94009192d4d5400960100709144003007085002591440028070850070913ef030070850025913ef028070856a68e40fa82b529020447268800001170b3ef00008b854fbc00004b2cbf900054614003c24bf6c0009c040b70235346008c7040bdc226046003ab052fdb002918a97e480054010f36c00216087992001500403c300102ea077a21a947803b282d4a3600ae096a50c002640b5283003ea25a940c00fa8297e3c0302494bf0c005fa4a5f84803e7252fc1802da9297e0601a7c92d91b00570496c860013224b641801f5025b206007d490f30c005fa087984803e7243cc1802da821e60601a7c900961011bb6000c0108dd200060080259408dc6000604832ad8015c04195480018020096501951800181207986000b55014430005aa8036f0004554006a8096aab2fc0400c60997e01001504b52812085824076842d901201fb141a10425f81204a1152fc030027120798480a09500d824012ca800c72162054000810f8a2a055e2001622352800015f0401fe22d9000014a0406ae40005444bf0000c96080e5882d9000051608f300000fc2409ba4079800038d0432a00023582013cd0237000018120ca8000aa490510000087a800974028c9007980017e810288000087a80498801440014700805100029ed401b0000e2aa006c00118f5001b000144a8591d40283a00031802448d00168004c208005a0078f14001b0020c2a0b0d300009004ab8a1023500390802f1cc0001e091f848021cc0001500cde480007809d50404e6600c9080000901554081584c0000301b7e0849bd4059120012c30ad7c40000126c7b140000502731200001801395000004120c480535403c198631b20fb4c2429e40⟩
def w9 : NamedWitness := ⟨.typeQ,0,[3,5,9],[3,3,3,3],1531632,[7916,6030,2010,2010,974,0,0,40,0,0,0,0,0,0,0,0,0,0,0],unpack 20 467 0 0x163a400022c16c6dc0004580d86200008b05b0a90001160a00fb4800f902584700008f0100c2e258398001f681af4a000116035e5e00022c06b8f00004582d71080008b0500f902570300018a4100f90256f580018a41007da4003ff128ca40007da0d17980018141a2a20003f60b450e0007ec1688d80004302d10d80008605a1e50005ec8b42bc00080016850c0010002807ec1282840007da0d03580018141a01a0003f60b3ffe0007ec167eb80004300cfc980008601007da40063b127d740003620cf6b000200059ebb0004000a00fb48007da24bba0000ffc1007da400012125d64000fb40803ed200009092e7c0007da0401f69000048497230003ed032c600000120658540000240c93200018141924900030283245c00061906484c000c320c7ee000181418fc1000302831f4c000619063e2c000c3208021811d6640007da0ba890000860974f700010c12e8aa00021814010c08e6220003ed05ca280004304b9378000860971cd00010c0a00fb4800024234f20000fb41007da40001211a7240007da0b4d700008609699300010c12c9a80002182592e40004304b12600008609623100010c12b5680003ff256a640007fe4ab9c80000c45556e00021812aaa60004302552c40000622a97300010c0952cb0002181200fb4838d900010c0270a400021824e0dc00043049bca800086010043041b288000fb4535ca00010c026b5e00021804d4340004300800122001f6885a480003ed0401f69000fb442d090000090259dc00021804b34c0004302940a0000860927f900010c124b180002182495c400043028efa0000ffc91dd90001ff9234f20000310462b800086048c4980010c0917f1000018822c4c00043004582c0008600d1ab000079c1a3518001f6833f218003ed0655a80003ce0cab08000fb41b2758003e48364ea4009dc065a760003ce0cb4e6000fb41898a100009031312a006050625bc4000240c4b72801814188c3e000f3831175c003ed0404e858d4d54007ab85302a8007da085bf200079c10b7de001f68202742c08f6a003d5c207cd4003ed0404e86802743000f2a003ed0344005809e0168800600bcc2d1000a007e45007da44fbc16007e459f781802f30b3ef02801f91401f690d2184001f91567708003f22803e020b13080040c28e8e10007e4597f22401e70ab671c803ed1404e86802742c0a38e4014e0a11e9c8084f15e6081013a18809d0b1a948100f954851102010049013a1a006d020082a908c5ca03f9140006b1078936805f32002f10962600003fa06bfb00010662809e022baa0000bde2d6b200020cc500826251000000f6419f780003f60b25a000023706412000046e2bb7c000100496f6000030292dc3800136305b360000c0a2b5ca000377c163fc0000280ac2e800005024003f88a998000d69054910001bd02a88000037a014fbc001386829cf0000de82534d000431229d1c0002614938f40000d58a6540000b8914c5700026c62980c0002e2452ed40009b1824e780000500492d00000a028c0600037a0115840006f4022880000de8044bf0004312288dc00037a0910740010c48b4f9a00008706627400010e0a6130000a9811f6e0003448a20100003d01438f40011764867c8001b009092d00036a120d4a0006d42410e00009b24820e8001364904020007060a07ce0005f30406c0000c36480ca80013645017a0002f98202be0005f3065fd1000ff22cbf90000f38197ed8001f6832fd20007da065f92000ff22810984004e858d4d1800f76056ce30007da6815694003ce189811800b89052fc90000ba08799200017410caec000d68a146d00090d0406535811e98006f1842379001f10283d74002434506564007c40a0a51800bc004145b001b4a081f2600560c103d74007bc0a0426cc03d2c001650a079c8026c6340a3b001b4a280a7a003de05014ac009b28a028c8026c60404e86801e1800ca6c40369000fc68805d600023c500b5c65388c0037bc10138a8538890038cc1a710c0055e134e20c0068a2622c600046e0808fc41e6078000486810984003e418d4a3c0248c8405d15897e3c0224a852fc24027164a5f8300090114bf0300b2e921e61200e64243cc1800480687981805974d0a2090012b1211b920003c241e624004ac4832a48000f090511e000ef2a0a2120021a240f3780173aa81e61800e74d028890010d12028860039d5403678028cda804d8d0028f80035e48043b0001141006de00be2d200d860005024058928006fc000bb841e17a80f0bd00cb586000d509a57c1000b700113220005a00216d40009c00c26a80e0b229c4080072a2cbf01004680500aec800fb431a9409007fa280205c16c80902273282497412fc0901f5c2a5f80203ed090f300407da121bd81807415432a0300a14486540200dd4503356a005e3b023709027eb4846e06034d150128e4032a0600fb450510240257920de64803cc2406018a0798180afd540f30102dee280a21200df8501440c057eaa02880816f71403ed280178f000d82401f69200fb5400a22400f16201f694003758003612000a05001b2401d78a0d9e94106cc8000c720ca34d14b83a01f52400008104e58680001a01670d0000463cc00003750100112601862a0037048d4a000173304000a98010f045b20000aa60200f68c0264a40053d112fc0004d1408045110f30000130a08052a30079c105b2000229d04798000333a08052a3005c4901e6000321304052798032f880ca8000caf82028ecc004342046e00061e0106540012668207538800434202880000514100b08a0110f3009bc90037cc403cc0012930205100020ad0409289803dd0801ba8200a2000b630101654a003874003cc000572480f765001b9a001440003772402b390010e00082a1405cf2800d80002e8240144000b6e2815ff5004ada003984800360000f38a0293940151040063810006c00178a08288e501089a00c778c90ce42000c608b9981011f4600f9a10003f0039e408207d3009888800168005dc0401f6a8052d8c0006c0088982081f4c0002400e6302000420079ab426852802e750092d160000f0897f4101b8460000a80432810000f00efb9a0149d40431660131a200002401002080003001b7c1043b660000180d1a4100002c03d25a11f414091088000012046aad017b6600000a033f0500fdc6000006004d4500000803416a02eccc0429c40000020246450119e67af6221972b08531840⟩
def w10 : NamedWitness := ⟨.typeQ,0,[3,5,11],[3,3,3,3],303411,[1782,1244,448,398,968,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 18 249 0 0x5a4800004606d1d4000230361880000249b0a90000124d84700000916c1cc000048b5c780000245ae210000122d70300000916b7ac000048b4652000ad05a2a20003da2d1438001ed1687940015a0b42bc0007b45a1430003da2d0508002b4168068000f68b3ffe0007b459f5d0005682cf6b0001ed167aec000f68b2c600001181961500008c0c9320000090649240000483245c000024192130000120c7ee000009063f0400004831f4c00002418f8b0000120bacc80000915cc44000048a71b200002413651000012080b7c4a218c001e40d106c0030a16882d001150b41a98001581016f893f218003c819f858006142cfc1a0022a1679330002b0b2ad40008a81876de000ac4a556f00056269fa540004934f9ca00024989895000124c4b728000906230f800ae02d4d54014f41016fa811ed400b6e1b3b82004544d2e60c00561697305002b0a009c228800b019a8a00c7228800601218b44002808a85a0bc2c00ac28027089f782c066a2cfbc0c030a167de0501150b3c68580158508f4e405362d3890004aa25a948101c5934b980004745008689440000031c19f780003a82bb7c0000c705b870000c702d7280005f814fbc0007d8080b3c44d3400001209d1c0000c704c570000bf025da80005f8912fc0005b04883a0002d82662e0000230b313a00011850060092fe4000d3816a68c006500a6046003880432bb000db8a026e1028e30006102020f5023d30047b8207a58007981014ac003cc0804dd400f0c005198807b50032d10d4a3c0196816a51b009284b5286000d025a942400920200c741a9418024212d4a060167c100f6a097e3c0156014bf0f000844a5f860009c2403da825f8480251252fc18028b9297e06022e492d91e000da496c8d8049424b64300068025b2120049092d90600a96496c818059f043cc3c0021021e6180027090f3090087c08798300517040782807981804f8042378400388200f5d02377800075211bb6007fc908dd2000e20846e480019242371800ff9211b86003c8106561000e20832ad801ff04195480038820ca920006410070280ca8c0047c106543001e4a81e6f002cd540f33c000902079860068090144f00024080a21801a02401b78007a121ba9501cc4802044c001aa052900cbf010040e1405348019a486a5024009e282501003049097e048036c50ca80c0110a81031401c31011b8480380508dc0c042c480474806540c01f228103140317900798480d9c503cc04015c480a20200ae1400aea006c120137440cd4a0660100018e407f86891d940301200004081808d00082002e82005ec235280002e804004842d90000144140228800d2084bf0000e340806f082d90000e3408f3000016824084440798000754040ac84065400034b0423700032d120ca80019681004c900a20000898103df1001e2100f30003ab020510000afc1035c1002880028f8100a20003808801b0005c5441b0ea06b1d0037c58b40b10006302d3102001f800ce8101c4880016802df410006c00806a80cc94016b180004802a601059f2802cd4000078066d9a033530086440000a803550415a040000780353040c3e601e80800009010c0082d74c0353900000601e0810ab62813d840031c60000126d08140000501c80a0000082170902fc998263a036322321f00⟩
def w11 : NamedWitness := ⟨.typeQ,0,[3,5,13],[3,3,3,3],63992,[372,342,114,114,36,0,0,0,56,0,0,0,0,0,0,0,0,0,0,0],unpack 15 313 0 0xb2230003616c748000b09b1b70002c06c238000b09b0730002c26be6c000d89af4a0002c26bcbc000b01ae060002c26b7ac000b09a2f300036168a88000b05a2870002c168578000b05a1430002c1681ac000d85a01a0002c167ffc000b059ed60002c167aec000b05003c89774000720400f225d64001c8100e44973e000480400f125c8c001c81926400036064924000d81922e0003606484c000d818fdc00036063f04000d818fa600036063e2c000d8169e40002c25a724000b092d240002c24b424000b09a35600012068d46000e41956a00012065584000e4198e50005214047122683001c818997c005204080122617000e41897cc005204000917043000e41b2758001206c9d4800e41969d80012065a73000e41a804800520402b222628401c818989500520402b2225bc401c81896ee0010a625b94014810b7e40012042df7800e4d00e5400f2a003906c4c0600149aea8180052688006001459f781800515a4308001492c4c200052403c3900ec5798204055b40e431a948102e8900e5400da040722428250006b104a8d00788b1300002a06baa0001209a20000048167de000120592d00001206412000048954cc000231549100008c5510000023053ef00042094e78000231534d0004205180c000231456100008c5144000023044bf000420511b8000230441d000420989d90001c2533200007054c260005e047ac400074910080002d943e700004610f66000098438f400048997f200088165fb600274597e90001e165f92000cc588c20004a15a9a3002e814c08c00c5152fed0042854bf6c013b152fd20014454bf2401ea143ced0042850f36c013b143cd20014450f32401ea3402a5028e30011cd03d74003c140f39002b81014f4003c140519002b81018f401ae400f0c0039040345001bc1006e40025040156002a950053400071400e10031a100588a71180072069c44802749a710c001e269c41800cc988b18004a05e6078008cd02b2c02a086a51e019985a940c016e908ccc4bf1e007a052fc2404ec94bf060051252fc0c091692d903005ba43cc2404ec90f3060051243cc0c0916903cde002454036780449501e5400a3e00292401b7803a55006c300112400df803d2900363004904006cc0124907154054d0001aa03c0b4002dc00c750002d004db40009c02e0d009c8a7102000c165f80800cc50474c002c86a50240fd1402c300fc216c809029a50072c070484bf02417a952fc03056094bf008043352fc010630d0f3024036343cc03056090f300418c340215011d300f3090390503cc040c35405101030d500d82408f240288100e09006c2401d24006c9003c9176540a0900fe0c0018e50bb14000910476d22e34059500002042103400015019d50000340d9d403031e600001c4101f8c0284800e046a50001960405fb16c800042210390c04908006844bf00019204f3000028410390c2d9000209040553079800044c103d6c00a08020e40f3000213040d93032a00051010364c01c8808dc00027141950005c81026c805100008904156300a82004b100f30007f81028800124041683005a10051000a1410426800f30003994011d00288003e2900870010a2401b0001f0900510007c240665017ba000d8001ee50472804224001b00038042be5011c40006301338d0202c00168007404053400e9b01ec10003f004a01083ac000b402e40427fb0001b00d2410004800c6b429db00009013501000210011b43d450081404333114a20000786c2c1027ec00015010e04137b00003c0378106a2c04a880000900e004000180094906e6c01888000030286040000a00ecd0e8d40b2d0023cc000026e02240000700105023cc0000141c714072300000302b05010d400d500000080a3240d8300c120000010800547348e6cc4e3b40⟩
def w12 : NamedWitness := ⟨.typeQ,0,[3,5,15],[3,3,3,3],67841,[505,345,127,109,276,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 16 191 0 0x145440008f968a1c0011f2d0af00023e5a14300047cb40340008f967ffc0011f2cf6b00023e59ebb00047cb2c6000019865854000330c9320000161924900002d3245c0000586484c0000b0c7ee00001618fc100002d31f4c00005863e2c0000b0d106c0038c5a20b40051cb3f0b000e3167e0d001472cab860014e1956a00051c33128000199661e4000332c4cbe000161897cc0002c3231980009063c13000120c63e600024189f4c000482eb6a40009055d548001209c7a90002411a9520004831312a0005a625b94000b4b5355000fe1a5cc1800e8b4b982801d1401b514400300ac9688005014728036a27de0601592cfbc0a028e56a68e40528ad4a4081742400e894b98000368688000010d2cfbc00021a576f80001b4adc380006995ae50000d32a7de00032054d34000640a74700003694c570000d30976a0001a6112fc000640a0280410740001403317000019966274000332cbf90006d0597ed800424a032646a68c005642195d80079840f4b000fb280a56001f65044243528f0095616a51b00aa92d4a18004525a942400a30b52830062096a50300ca5297e3c030f252fc3c002b0a5f86000da94bf0900979297e0c0179852fc0c04e4096c8f0007a92d91b00aa825b218004504b642400a3496c830062012d90300ca421e61e0015a43cc30006d487984804bc90f30600bcd21e6060272240281011bb6003f842374800450846e4800255006da046e300164108dc3001fea0cab6008f841954800450832a4800241006da032a300164106543001fea079bc0084d40f30c00da480a21801b55006de0023aa0b61401c280198b0006a8133e080aca25f80801022b528120a6a90325425f81206f650ca80c009d211b818080d4195030101481e612057890752a02624000639040b68a3cd00d9200004081b2340c09000a646a5000065c2b64000065941391097e0000c28403d905b20001fb047980000cb4812aa03cc000414080992032a00039a0846e00070a90654000e1420a20000bf24116900236403cc000fec20510000bf040fc100288002c0040288000fe4801b000678909f9a027f40102d8776040018c0ba982001f8029e04002d00bdf080c8d0001b00ab008017d02b1180004804a9842176802130073c60000f073da100e160000a80a30105b14000078046410217601c0a00002406b90813cb00c090000060460043016800004833a440000501f1480000209389036b6537e212cfc845540⟩
def w13 : NamedWitness := ⟨.typeQ,0,[3,7,7],[3,3,3,3],8,[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 2 1 0 0x54⟩
def w14 : NamedWitness := ⟨.typeQ,0,[3,7,9],[3,3,3,3],5962,[34,30,10,10,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 217 0 0x1611c000616c1cc000c2d703000185adeb00030a008800a24bba0001410044005125d64000a08052001092e7c000504019001049723000282010869e400018a014869c900010ab5680002256a640004480520b4900004080520b424000408efa0000891dd90001020148969d8007832d3aa003265a748006080521a436000a0aceec0014900a41626c001411d1d80029205106a6aa00a020148690c20028ab3b8400524029058984005147470800a2847a7203a56a52040d936260000316baa000060b7b00000c56e1c000712d7280009253ef0002c0a69a000501315c00050a5da8000a044bf000284883a00050900e801c11a9a3001e0b5322004c56a5b400082d4a9001315a9490028081641302300220a6022006054bfb40030297ed8006052fd200300a5f92007812da8c000825b48801314b66d0002080f40b6520008296c92005010f48c003021e888018143ced000c0879b6001810f34800c0a1e64801e04052811e9801d04145b0014081f2600cc103d7400a0a07a58017040f39003c08147600285014f400a0a02958017040519003c080cd003c300268d388c0040903e83528f00bc106c825f8f001c14bf090085297e0600ea43cc0c01d486f64801c108dde0051211b920085419524010481e6f0021500d9e00aea14d41008000d50134da71020068b4e202007269c40301e480721a940903e2826c12fc090472a5f80201290f3004025200d40dec0c018a09b40194046e1206c508dc0c042a0ca8180854012807c803cc24150a0798080c24051010184806c120295076a091401d980031c8c91450a80650000204051a0110020401411a94000200805116c800010080140108897e000250409885b200025047980001a281e903cc00051080710237000400832a0009c101640288000245002a01720130807980026040a200028082c10051000700805100029100360011220036000b4410a80c100856000c60b88101e601110003f0060083b30002d0070083730001b003c2838300588000480350400a0000420030449a8085006d628c200007842008000a8040107460000780309021a000048124100006001ea0f4c0164000018160100002c060a19d40d48000012028d0000140f8a009400000c010a064c01e4000002050502e63b4a355487300⟩
def w15 : NamedWitness := ⟨.typeQ,0,[3,7,11],[3,3,3,3],2,[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 0 0 0 0x0⟩
def w16 : NamedWitness := ⟨.typeQ,0,[3,7,13],[3,3,3,3],14653,[86,93,31,31,53,0,0,0,15,0,0,0,0,0,0,0,0,0,0,0,0],unpack 13 171 0 0x2c748000496c6dc000496c238000496c1cc000496bd28000496bcbc000496b818000496b7ac00049403e4977400030100c125d64000f8403e8973e00030100c225c8c000f85a7900004a5a7240004a4b490000494b42400049406c489a0c003e18985c00aa5b1312003e1aea92003e1007a25a76002e865a75400b065a74800b05a436000f84b136000fa40108898a1007c10042225bc401f05a9aa801c86c4c0600f96baa0600f95a430800f94b130800fa65fe38008165fe3701215a9a3906c95a9481001256c88c003247988c00324006b10a1d6c4c0000c06baa0000c2627640007a407446a68c004816a644012456a56c008216a548012856a52401e054bfb4005854bf6c01ca54bf48015a14bf24032812da44012452d96c008252d948012852d92401e050f3b4005850f36c01ca50f348015a50f324032810a38c003f503d740045503ce400c05014f4004450146400c010135003c3000f869c46001f0404086a51e014a14bf1e011894bf09009814bf03013210f309009810f3030132103cde005b500d9e00a9511bd01d100ec30006a82f3840208a7102002c5a71010014907321a94090181408c84bf02437c54bf00c0d654bf00417490f300c09e50f3004174903cc24005500d82405a91805029d00018e43f8d1d750137000020407cd05d91a940003b8403285b20000345070912fc0005e8413e42d900012611e60000661063103cc0006c040554027a02370000b94195000480401f402d20228403cc000a810ba900510002e04028800269400d80065a4006c0013942b3403e4000630128b40eac000fc045250c230002d01089440cc0006c03f01168b001640002404321105d01bf0099b0000787a42400054025240003c0d03400024114040d6c09d200000c0ec8443f40d04005ac5eda0000095da941810011a00000501694039400000c03e504f400cec000004150505230b768c1993c480⟩
def w17 : NamedWitness := ⟨.typeQ,0,[3,7,15],[3,3,3,3],2,[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 0 0 0 0x0⟩
def w18 : NamedWitness := ⟨.typeQ,0,[3,9,9],[3,3,3,3],29076,[156,144,48,48,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 14 370 0 0x2d240000f0b68ea000785b45a0000c0da1f8000616c8f8000c1200c22c23800150a01822c1cc000f0b5f6c00060900f095c0c000601018095bd6000181a6a40003c4d3448001e2699b80003134ca6000189a32900030080c08a15e0000c080c08a1430000c2d050800181406044f6b000061406044f5d800060400c24bba000300400c44bac800300400c24b9f000300403044b918001e0403044b180001e0402440060496150001808018495fa0006008060495df0003c0c93200018064924000c0b245c0006019213000300c7ee00018063f04000c031f4c0006018f8b000300bacc8001815d5f8000c0ae62200060172f60003008060869e40000c28018869c90003008060868a00000c28060468850000c0ad5a00006256a64000312b2e000018559550000c29c6c8001824e2f8000c0a6ca20006053636000300801882d24000302801882d09000300806082be00000c2801882bc50003028efa0000624776400030239600001851c950000c2d1ab0002a068d46001b032ad40003019561000300d93ac002a06c9d4801b032d3b000301969cc00300851d500600423da801b0201e5400c1100c116770400b45a5cc200484b4861000c159f2080061258984003052b08200184cbf908003456ce39006220243028e390420a024dc0031100f0e40308d388c8003456c8810062203c302888106c1211bc085109012b00018881148b130000420d7f60002a06baa00024135ac8000a81a200000cc2d05e0002a267de000240b3c68000a8192d0000540c8240000c25bd80000c02dc380012096cd8000302b5ca00048058ff0000312c2e800018954cc000840a922000421544000021129f78002e814e78000840a69a000ba04ca80000c1262b80012013018000302976a00048049cf000030a4968000185180c0008448ac20004204510000210225f8002e8911b8000844883a000ba0438f400030a19f20001850c210000c283528000c1410e0000912080400150503e700045081d88001e240e58000f0a0360000729019500045280bd0002284057c0011432fe880091197f20000c8cbf6c00094400c84bf480036065f92001222d4d18017514c08c00b4885b56001814096600cc408f4c0060084716001e142379002a020cb58007850656400a82828b6007814168201f260012040f5d00300207a580258503ce401c8281476007804053d00300a02958025850146401c80812d000f0c00300806d2001244030600062201758009d10084c002a8802ac0024469c46c012234e23000191a71120012880190a710c006c0d3883002445a947801e2297e3c016914bf03000c8879818006440966046ef003324237240031211b860210906549000c4832a18084341442403012079bc02b8d03ccf00c0081e64807e040f30c08a1a051120180d0144f00c0080a24807e040510c08a0204b400367800c0201b060049100bd6001888051f001544021d80062200dbc011510051600608860100de1800354069016a50240de8ad9012054452fc0904fa297e0080c110f300406088090c08dc242102846e0602a1419503015120a20480c0900618079848570903cc0c048281e60208a140a20300412028848048d01440c048280a20208a340488006c12030240288900c22010e080131006200182001b0900c0a00364800d109628318400063908a1a12c5070880001021143403c80048c79800000c08048c03c1003611a940004502036316c8000330203c300b44016844bf00014408060c3cc000078080f0c0211004210b640004502042307980002d0203c30048400c040f300020408060c0181011b80024010654001b0081388027080a2000078102418096200fc201e6000ba0406c401440008404084601508042080288003f0100f30007888139000a20004848031001810010e00060500c2000d800180500510006048151002a10006c0015050146003c200482000d8003f04168a031900ab18003183960100168001888120c000fc01e0082d0c000b40180082d0c0006c006008002400063416860001200d80400084006220b45018c80558c0001e150048120c072100002a003010661807e200003c00902000120330d00006000c68330c02410000060180100002c07e680001403f3439ca0661003c1800004be705024180000281985018180000180789000008040880fcc030100000083005030193e62201c25ce80⟩
def w19 : NamedWitness := ⟨.typeQ,0,[3,9,11],[3,3,3,3],82350,[306,468,156,156,162,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 16 213 0 0x169200004b26d1d4000960da2d00012c1b43f000258b2c600004b065854000960cafd00012c995df000258201384956a00027032acf80003065596000060c3b660000c94aacc0001921475400ea040271167704004e16cee0700062d9dc0c000c50a38e41320a11e9c822214237810a3e4d05e0000a219f7800009cb3c680005285bd80000570b70e00031e16b940002652a9980007e24034889f780011b8534d0001bf098ae00012092ed4000265225f8000dfa441d0001bf0cbf900000c197e900016a32fcd8007b465f89000fc8b5346003a914c08c0099e297e48009c443cc9001388801b1023d3002e80832d60070c506564006b0a07c9800e1140f4b0019e081e72007cc1014ac00d702028c801f31403c3001898d38860000d188b0c0001a2d4a3c00e745a946c01028b52878016316a5090018e2d4a0c008144078e0d4a06000f052fc78018c8a5f8d802a114bf0f003fe297e12007fc52fc180150880d5412fc0c01c8096c8f0016312d91b0040a25b21e0058c4b64240063896c8300205100ab816c818051c10f31e003fe21e63600a8443cc3c00ff887984801ff10f306005422035500f3030072020300808dde00dc820ca8600480414478001208042200f37805be081e6780600103cc9004f820798601d4040513c0270080a248027c90144300ea1201b3c00c3440e8a8171d005766000d5009841001170021220004e0092465f80800062cbf00800b5197e00c051e32fc00807e45a940902768a5f81207e714bf00c0146297e00809c443cc0300518879802027110ca80c01b0a0024808dc2421f0a0ca818051241a59007984805a140f30101c2480a2020384900d82403aa200d8480274413828295900018e40c31a000488019440008b0030882b8503cf200004082b8340000d00348807fc007090024046a50000708201b705b20000019202a7002e8425f80005d010300416c8000744100a880f300000d81000980219203cc0004320865400000c100964046e000744106540010e0200d88051000052820ab08013e201e6000750102880006d920990801440015d8201b00005a44028800282880360003cd10036000ed220036000694424aa819e100018c01609a002d0006a4401088001f8029104114a00016800271400498026440006c01c80200090002a4406fa00c48c00024013982023540582803a830de4900003c1e9c040751806488000150132020121006c060075200003c04aa082be300889000012015f041891806308000030159020000500814429a281609001d46000012a2d8900a2800000a05d0900000c0708a01450026a600000206fc905c4621242222d8902780⟩
def w20 : NamedWitness := ⟨.typeQ,0,[3,9,13],[3,3,3,3],9588,[58,54,18,18,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 13 420 0 0x24800212c8f8000906c88c0009040108b1d20001c500222c6dc000914024800212c3e80009040088b08e00024500922c1cc000214024800212bed8000906be6c0009040248af4a00008500222bcbc000914024800212b9c80009040248ae0600008500222b7ac0009140248a6a4000081009229a2400020699b8000206994c0002040488a15e00008500622850c000e1401889ed600038500d227aec000714024897740002c10072002449759000101002125cf800120401c897230003410091258c0000b04008896150004810021257e8001204008895df00048192640002419249000241922e00024192130002418fdc0002418fc10002418fa60002418f8b000241757e00024972f600024900721a790000414008869c900024100221a28000091401c868850001055ab40000895a990000815970000085595500008538be000249363600024900720b49000041400842d0900024100220af8000091400882bc50002451df40000891dd90000811cb00000851c95000085a356000341a351800301956a0000819561000181002122683001206265f00090400848985c00481897cc00241b275800081b275200181969d800081969cc0024189d9c000897aa9c000895c49c000893de9c000891f89c0008988ca400181007322326000605a9aa8002356ce600043479e600040428ea80120403ca800946c4c0a00416c4c0600426baa0a00926baa06004240248a5cc200105690c20010567c82001052c4c2001092b082001090b4924024997f8e002457998e40251004b028e390071403c390091400d0a711a400c97980ec00c95b220402515b20ec00c93cc0ec00c91e60ec00c9016b028881039a404ac00092414d4012c0006b104a340088b130000241aea80002c900b22880000101682f00010240188010127de000050678d00010064b400005064120000525bd80000905b870001b25b360000925ae50001b058ff000032585d00003155330001925491000190544000019153ef000460539e000191534d0004604ca80000914c570001b24c060000904bb50001b049cf000032492d00003046030001904561000190451000019044bf000462446e000190441d00046053320000a24b9a00001244020000a2438f400041433e400041424b40002241a9400020410080016040f9c0003040d1400062405e8000304057c00030401cc97f200068597ed80084597e900034597e48003cd88c20001c17998c0021101141a9a3000f052fdb0024452fc9003d343cdb0024043cc9003d442dab00090428e3001b14238b000b142379001c14196b000b141959001c04145b002d140f5d0024040bcc03d2c0024503ce401481028ec00b4d014f40090d014ac00e0501464014810094003c3000d14030600080401b9000d840156001c0400e100038400750003869c46c011269c460004269c4480062400d00023001c8a710c000c1a7106004490044006cc6a51e007410163006484bf1e005014bf03001010f303001010a21e0020d02430090808dde0004108dc300c490654300c490511e00189051090088903cde011c903ccf0090103cc900b4103cc3019cd02889008810144f009090144900b4d01443019cd0144003678009040360c00d240e1403f40238c001aa0a7c10006f001cd000270068d00e229c408006165f808014165f80400815a9409009352fc0903c452fc01024143cc010241428809004b4048c08dc240fa908dc0c040906540c04090510240ae9013a00f309078140f30300e240f3010343405109007140510300e240510103434025000d82404890087040045006c240249001b2400850e7501c300018e42c4d0002440c2d070504e5000020419cd00003404cd00730008879800005c100730074802411a940003404028c5b20000c41020300248022112fc0004c04004c3cc00007c10173008842d900010c100e307980002d04080c0052004840f3000180101b300488012102370001204195000510402c801b101440002004074c038200b4403cc001181002100a20004404074c01c200c4401440017810024003cc002c24100800a200020501120021c0014140888006c00050500510004c9013401548003600058502e200604001b000541066500d900943154840018c11641001680007100c3015c4000fc01c81032300304000b402c0100090003010483010840006c023c100048012c1055b0068400024036c104350149005c30000784560406cc01c200005403e04104c016200003c037040c4c0000900dc100006000ad041300000c056040000a01834189409cc00000901b3406cc00001409c5012300000300c140210000008054501a300908000004110502332f8485e7107640⟩
def w21 : NamedWitness := ⟨.typeQ,0,[3,9,15],[3,3,3,3],1692,[10,12,4,4,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 184 0 0x1112c600004100912c2a0008100912bf40008101112bbe0004168a000024b442800124af8000092578a000499570c00208084956a00080cab3e00106559600082cfb4000852b1a00042b3e4100224ac20801120035883110090dc38000c56b9400044a7de00080534d00028a62b8000812ed400044897e00052441d0002832fe40004597eb40022b5346006052fdb0010a97e4802c50f36c00428799200b040f4b00302079c80281014ac00c080a3200a140c83528f00305a946c0512d4a2400416a50f00a0b528480305a941805120241a940c060297e3c01d101a004212fc6c028297e2400414bf0f00e0a5f86001052fc24038208412fc18021297e0604892d91e00a496c8d80a04b644800825b21e01412d909006096c8300a24b640c07021e63c01c10f31b018487989001043cc3c03821e61800410f30900e082100f30600848798181224164046ef006040f3780a920799e020103cc900a081e6180c040513c0412028920141014430180806cf007441ca04d0001aa02468008b800c4001bc00e20004e023197e020064cbf00e02265f804020b2fc01820997e004062a5f81209252fc01018a1e60080c908dc24244804803cc242e287d409a00031c848d0a2836402860001024d240000d00a2024010401046a50000e0ad9000042406803884bf00014082482d90001808f300004241e40798000c042370007120ca80038100880a2000101099005100f30005820510001410b1002880034100a200088801b000c24006c001222750248048c0018c14c0800b4000c40280007e01a040280005a034044060003601b040012000e2283000090168213402a61f880001e1e60818c05100002a04010c1805200003c0882113000024088216300e40000181304048000014032428a000012284402802080000140628000060324088024c01900000080c505196e233c21c00⟩
def w22 : NamedWitness := ⟨.typeQ,0,[3,11,11],[3,3,3,3],5,[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 1 1 0 0x30⟩
def w23 : NamedWitness := ⟨.typeQ,0,[3,11,13],[3,3,3,3],35895,[108,300,100,100,92,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 14 212 0 0x2c8f800020b61f4000105afb6000082d73900004169a9000020b4d12000101a66e000082d32980004165dd00002032eb2000101973e000080cb9180004066343000203316b80010589a0c00080c4c2e0004065a760019021695c006c988ca400640847b500960403ca8012634b98400c8597f8e00642851c720861403c390192211bc088c890b1280035884c0db274000442cf1a0000c063c1000060adc380018016b94000104aa660003a153ef0006e0a9a68001185315c000102976a00008144bf000230220e80011850322000411a9a3000202d4c8802a056a5b400340b52b600b405a952003f0a28e11a949001a0297f68022814bf6c02ac0a5fa4005804070825f92032c14b6910054025b368006812d96c0168096ca4007e14b6490161021e768022850f36c02ac2879a40058043cc901b20a14718002050528c005c281f260014040f5d00640207a580148503ce40258080a7a00c804052b002902028c804b0500f0c00648d388a802e069c43c02a034e21200589a710300340b528f000c4406c825f8f0008252fc3c0190297e12009814bf0301900879878032043cc24013021e606032010531011bbc01d81065490032481e6f00b0040f30c08702028920224101443021c0806cf007b44454a07090001aa049d68001380f6469c4050110b4e20182385a7100403428221001b10d4a0481c0509c2004a212fc090380a97e01827894bf004190287980609e443cc010640a01c202370911e0a0ca81820c5016100798487f8503cc04036280a20201b1403609032123905049880a58c0018e4aa8280012205f44320a136900002041f4680001a0ad440b0800d8806808d4a000288102108b640000c8104b2002e20204225f8000d004188216c80013c0409c20f3000026041dc4035040f30001a8086f60002e040c84046e000d0041950009a020a2000118102910152100f3000960205100011850c8880288004fc1030200144002889006c0013c880b1005a10006c003005001b000a488501404f202ee30006305aa4a15a302a820007e01a6043f0602004000b4067408ba8c04808000d80aa0100048001c88dd0c0a008000480b30109c284024028660000f0f3c04000540e9120e540054604c080000f021c080f8c079100001205c810000600288822500f618060200000c0d20225a5069480190c00002653c4820d000001412c68000060a21405c80268c00e1000000856850a718faea3a1a272a00⟩
def w24 : NamedWitness := ⟨.typeQ,0,[3,11,15],[3,3,3,3],2,[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 0 0 0 0x0⟩
def w25 : NamedWitness := ⟨.typeQ,0,[3,13,13],[3,3,3,3],11796,[80,84,28,28,6,0,0,0,12,0,0,0,0,0,0,0,0,0,0,0,0],unpack 13 309 0 0x2c88c000916c748000626c6dc000626c238000616c1cc000626be6c000906bd28000626bcbc000616b818000626b7ac0006268bcc0009068a880006268a1c0006268578000616850c00062681ac00090680680006167ffc0006267b580006267aec0006140388977400030100e225d64000c040384973e000301972300068100e1258c0000c065854001a0657e8001a04038495df00030192640002419249000241922e00024192130002418fdc0002418fc10002418fa60002418f8b00024169e400018969c900018968a000018568850001852d240001852d090001892be00001852bc5000189a3560000c1a351800381956a0000c1956100038198e50003c1008122683001c040104899e8007018997c003c1008122617001c0401048983800701897cc003c1b2758000c1b275200381969d8000c1969cc00381a8048003c1006222628401c0402888989e0070189895003c10062225bc401c040288896ee00701896e5003c10a38e4038d012024070500bae401050a2204038d00a4040809038500e10001ac40e0db130000301aea8000309a2000003019f7800030592d00000c190480000c16e1c0000456b9400004554cc000145524400014551000001414fbc000fc94e780001414d34000fc1315c0000412ed4000045180c0001411584000149144000014112fc000fc111b80001491074000fc100422276400021626f800061531700001053104000704008810080004450f9c0005010f810001c10f660004c197f200060197ed80080597e900024597e480044588c20003c16a68c004c16a5240004d4c08c008c14bfb400e054bf6c01c814bf48003414bf2401ccd2d924000450f3b400e010f36c01c850f348003410f32401cc10113028e30007140f5d0014140f39003f14053d0014040519003f040489001094046e000214044a00109403c3005d1401b90014140156002a9400e1003b840075000c069c460018069c448020269c430009069c4180112622c6000f25a947802805a940c027052fc3c015252fc24072052fc1800d252fc0c09924b640c027243cc3c015043cc24072043cc1800d043cc0c0993428878011340f33c014040f30c030340513c014340510c0300404aac028a404a880042404a58022a40367801f2401b0c0140401458026a400d8c03b84006cc00c040e14001aa00c51000b70050d0006f00dcd0003300c8d0002d00dcd000270208da71020030597e02003054bf02411c54bf00c024d4bf004170d0f302402050f300c024d0f3004170d01c3023709026140f3090b4140f30103a240510103a140360901c2403601002140288100e1457140a6403c0c0018e4c60500024411cd15c502990000204430d0000f4036d00003411cd00531e600002204088c0122009c46a500016c1006316c800051040e4c03b2006044bf00016813cc00009c103f3008c802310b64000310404cc1e6000110104c3009840f30001d010333023700028241950005b0407c80510000985050300908024100f30006c040a20004504158c00f200510009f0406e800f3000ce502f200288003114021c00412401b0003e140144001f1413a80036001825036201304001b00038109d50109014530006301f514106c04810003f007c0421ec000b4029810a43005840006c028010004800bed0b830000900fc04275403b4041cc0001e16dc1029b021080001501c01075b00003c0ca04238c0522000024090040001802fb4288c03c200000c0ec0416540e740070c00002625c900001c018500c40090c01b200000504614070c00000c0ac500000814c90323013c800000417c501f316a088e7127f40⟩
def w26 : NamedWitness := ⟨.typeQ,0,[3,13,15],[3,3,3,3],1668,[11,15,5,5,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 173 0 0x51510000a68a1c0005342bc00029a14300014d00d0000a67ffc000533dac000299ebb0001480a896300001080a8961500010802895fa00050808895df00020b4500000a5a2140005257c0000292bc500014d106c002967e160014b2ae180081956a000f0cab3e00206559600102cfb4000a52b1a00052c4cf400306260e0018200a226278014202a225bb800434400300a99f7818054b3e41002a4ac2080152b66d400851e76a004280520202a40fa01f0001ac40a6d2e60002168d100004b4400000299f7800012b70e000115ae500008a9f78000a54d340005098ae000124bb500008a25f8000a9107400050cbfc6000840424bf90003065fb60008b2fd6800c56a68c00f0a5f9200b843cc9005c2d4a3604096a5090144b528300ea5a940c0d1297e1e01014bf090210a5f8300b252fc0c10525b23604092d909014096c8300ea4b640c0d021e61e01090f30902148798300b243cc0c10520799e028903cc900d081e6180f040513c05020289201a10144301e0833403e000354028d000270070cbf01004a65f806004b2fc02002997e00c05481c86a5024072a5f81216252fc0102521e600812909d011b84812500d007984874513e818c02d6000c7249146ca067000020458682280488d4a0001a15b200004285484bf00015082c82d90001a08f300002042440798000d842370008120ca80040105100005084a803480798003c102880005285480144002608051000d9401b00044a006c0058918e818402d6000c60fe84003f00f4208403160005a01d144b60003601c046a60001202b840ba01f011980003c12e909d819a00005405821c200003c16c22c300a400004821846a600680000305b088f419e000004a9e503d00000281a500000c034813002d80000083c90cd9e220ef24420⟩
def w27 : NamedWitness := ⟨.typeQ,0,[3,15,15],[3,3,3,3],2,[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 0 0 0 0x0⟩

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

theorem leaf_shape : (leafWitnesses.all fun q => decide (q.kind = .typeQ) && (q.special == 0) &&
    (q.floors == [3, 3, 3, 3])) = true := by decide +kernel

theorem leaf_names : leafWitnesses.map (fun q => q.names) =
    [[3,3,3],[3,3,5],[3,3,7],[3,3,9],[3,3,11],[3,3,13],[3,3,15],[3,5,5],[3,5,7],[3,5,9],[3,5,11],[3,5,13],[3,5,15],[3,7,7],[3,7,9],[3,7,11],[3,7,13],[3,7,15],[3,9,9],[3,9,11],[3,9,13],[3,9,15],[3,11,11],[3,11,13],[3,11,15],[3,13,13],[3,13,15],[3,15,15]] := by rfl

set_option synthInstance.maxSize 100000 in
theorem leaf_cover : ∀ a < 16, Nat.testBit a 0 = true → ∀ b < 16, Nat.testBit b 0 = true → ∀ c < 16, Nat.testBit c 0 = true → a ≤ b → b ≤ c → a = 3 → 
    [a, b, c] ∈ ([[3,3,3],[3,3,5],[3,3,7],[3,3,9],[3,3,11],[3,3,13],[3,3,15],[3,5,5],[3,5,7],[3,5,9],[3,5,11],[3,5,13],[3,5,15],[3,7,7],[3,7,9],[3,7,11],[3,7,13],[3,7,15],[3,9,9],[3,9,11],[3,9,13],[3,9,15],[3,11,11],[3,11,13],[3,11,15],[3,13,13],[3,13,15],[3,15,15]] : List (List ℕ)) := by decide +kernel

theorem leaf_edges : ∀ x y : Fin 5, (y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)) =
    (Kernel.edgesOf .typeQ).contains (x.1, y.1) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem leaf_main : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  unfold OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H1_R1.H2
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

theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H1_R1.H2 := OMA.NB.leaf_main
