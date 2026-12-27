import OMAReductions.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-! # Named LP leaf Q3_3.3: 21 checked witnesses. -/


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

def w0 : NamedWitness := ⟨.typeQ,3,[10,10,10],[3,3,3,3],228588,[468,1344,168,234,66,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 17 271 0 0x2c7480002126c6dc0002126c2380002126c1cc0002126bd280002126bcbc0002126b8180002126b7ac00021268a8800021168a1c000211685780002126850c0002116806800021167ffc00021267b5800021167aec00021164dc800021064d5c000210648b80002106484c000211643a80002106433c00021063e9800021063e2c0002104f76e0006314f70200063147bff0006b14f7a88006324f6d080063247ba3802800402f2803a2556e9c9014894f7a46006314f73860063147b9c9016e140290101ded69e5c0003f16619c0003f2624dc0003f1401d48007511abc80007505ab5c00060157124000242570b80002415704c0002404017485bc200025850024216e3000054156dc40002404054080150116d580004804005445b3b00071414c9200057c50005a131dc000279530980035425302c0020714b8c80002124b85c000600400cc41e9600060c11e7b0006d85000ca03edc00020943d9800207043d2c00207265fb60003105a9a3002193407e6c5b38c009d455b2b4005c4d02df30192c44c08c000a814bfb4006aed4bf4800046d4bf24009bed006330b6760003c04b66d0008c340230c1e6b4007b450f3b4006aed0f324009bed003350046e000060400cd401008000dc100f0c004f350033500396000061400cd400ca800018503b71002eb002be04021300190d40325400961001e6000900401c200037d402e9400f010017a0005404015600037d405d1402b510013b00183040105000f95400a20006c5400990003f569c448002d05a94780219340774c5b21e00aa89001b316c83c023d2410d4c4bf1e00d6814bf0f005d0d4bf06000dcd4bf03009bed004230b6448007a04b643c0054b47983c014b343cc3c0174343cc180025b43cc0c026fb400cd4012a200018900335003d080033040367801595400cd400d9200018100335002f88000604192c800a3e0018c1006de006b5500c95002408006d2002581006c60028f500db500048800522003c01005160028f501745000df805492400dbc004fd400708010cd4006fc003654006d8010cd41fed4001aa02760d6a50240bdcd0228316c809022e156c80502e2241662c4bf024040894bf01406aed4bf0080046d4bf0040850d001e30b640600dc14b6405008c340126c1e601409c890f301406aed0f30040850d00335004a46004d2400cd4010e180134900d824043950033500360600062400cd400bd180018900a22418605006c240589500c95002588006c1802405006c08028f500db5003c0800511800485005108028f50036241e6c500361405055001b14006d50d1a500063909d8342bb140002042760d006031a940001bc040150c024520090445b2000096c10093300f788036f112fc0003de04b6400027c0409a8802b51079800026a04116080458103cc0003a1040f30000c9540510000c95403794007e2001f8400a20001f81015320021c001e30402e94008120056440036000564101b02001bc4001b000a2010d6e503708c0018c14520100168001ad5003a5000510003134002d002a634001b00118540012000235404c8c000240201c500021001ad50d6e5037ecc0001e107ac9003e500006c002d340003c02a634000240118540001800235409ccc000030111090024500000b00473400914000028011cd0d6e503594c0000252af850000140a98d00000c04615000008008d5005a30000010a8f26865c892e51267d80⟩
def w1 : NamedWitness := ⟨.typeQ,3,[10,10,11],[3,3,3,3],480348,[816,3120,444,816,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 19 241 0 0x28a880002e85a2870000ba0685780002e81a1430000ba0680680002e859fff0000ba067b580002e819ebb0000ba064dc80002e8193570000ba0648b80002e8192130000ba0643a80002e8190cf0000ba063e980002e818f8b0000ba05e77a0002e855c10c00165169ece00009c979d220003c24003320f7a88002ac15b3aa005d03403ca8001cf5a7b220001224f7a46000d895b38e402ac1403c39000f755b220407c8240368100cc1598820000ba06619c0002e8189520000ba1624dc0002e890066080009c47a220000120403302000f311abc800066016ad70001741401772000de1171240000d815c2e00028b15704c000a2c1009d88004b045bc2000198056e9c0003cc1005c445b8c00011a0400f3116dc40006601010388002ac45b5600040e0402fd216cec0010385006b484c920003300531dc00025814c2600086a05302c001ab852e3200017404b85c0005d01001c881e9600040e1479ec00120050fd2000096243edc00025890f660006ae043d2c001ab8197ed8000b41622f60002d056a5d80029a15a96d000bb815b38c0096c156cad0010f850171cc0194444c08c00456052fed00267054bf48006f61407a4312fc900226852d9d8002e014b66d000cd051e6b40043e043ced00267010f348006f6143cc90040f8100f0c001865402130002e95006614002e8400798000ba0401c20007e15005e8002525401560007e15004ec001775401050005715003a80013e54007e00054d588b12001ac25a9478012f096a51200174056c87802be015b20f00618040285300e43212fc780198014bf0f0078c252fc180117014bf0300c5404b6448005d091e60f00618243cc3c01e3010f3060045c0407b3303cc0c01284900c43400a3e003e12401b78005355006614002e88006d2000ba0401b18002e9500522002525401458002e950037e007535400dbc00abd5003630008d54006cc0023550c4b14001aa00c39365f806006e05798018000c25a94060060055b20240648256c805018609008b8c4bf024103e252fc0501e3094bf008045c252fc0102f2893cc018000c14b64060060091e601406a2243cc0501e3090f300803d2143cc0102f28500b6b400a224044d2401b09005355006614002e88006c1800ba1401b020044550061940051180198140144200445500362407aa5400d85009615003608005754006c20015d50c4b140018e40bcd341d4c500008107410d6a5000071a240636200684116c80001a40102c2880264044bf000099004b640001c68900f90801fe041e6000076e040864200b28103cc0002a7810ca80000a5542d9000029550510000171540f30000de150288000171540510000de1500a20004475402be2002e810021c000ba01006f1401218800828400360002b80403c620050a10006c000fc01078a940018c009de340036000f18100b88c000b40173a14001b000119500048011f414002a301ae2100009003fd81063914067e0c366a880001e0ad7c040164500006c002e8d00015000a534055e300003c026d010000900b462400018014d01027788000030148e040164500000a002e8d050a14067e0c000024d8d2240000700294d012c0c005b8800001409a2140000302d18900229400000803962414ca200000102688523778880088450e680⟩
def w2 : NamedWitness := ⟨.typeQ,3,[10,10,12],[3,3,3,3],255846,[1272,1272,384,636,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 18 386 0 0xb08e0000782d83980003c26b8180001e135bd60000f05a3290000fc2d15100007e168a1c0003f0b43ca0001f85a15e0000fc2d0a180007e1682840003f0b40340001f859fff0000fc2cfae80007e167b580003f0b3d760001f8593f90000fc0c9b900007e064d5c0003f03256a0001f81922e0000fc0c90980007e0645c40003f0321d40001f8190cf0000fc0c81680007e063e980003f031f160001f8169e40000fc4b4e480007e056ad00003f12b5320001f892d240000fc4968480007e2477d00003f023bb20001f859cfd8000fc6cd3ac0007e3637360003f1b168b0001f8d8dc12000fc6c59c90007e34018042dfcf002af0622fd8001f9b117c8000fcd88bde0007e6c45b30003f35a9aa8009f1a981540027cd08f6a0013e68292b0003f340a758001f9a02dc5003ca8047a0201794011e819cf01800fc6cd340c007e34018042dfc1202be165fb69001f9b2fdb2000fcd97ed88007e6cbf252003f35a9a39009f1a9811c8027cd08f4e4013e682934c003f340a7a6001f9a02dc5003c39047a0a0175c80cd8579820401f86b529020048356c881007e1a03fc5003681007e129f780000f0d4d340000782897e00003c1441d00001e0b4f2e0005585a7610000300d3a3000111269cac000ff13313a000300100ff1130ce0000605896d00018028070e889370000a50804f88009f08d5e40001bc16ad70005280adab0001ad156cec000f30a00542003d82264900014104029a2263b800087053098002e80a9816000ee85009f105c6400027c12e1700052828f4b0001981479ec000f30a1fa4000c0c10fb70003a8287b3000552143d2c001dd0a1cb000030090e3d000378484a40000421405e800031832fdb0001f8197e900007e6cbf24001bc1622f60003f0b11720000fcd88b48003780bccc6001bf35a9a30023d1ad4b6800378d6a524004386ad9c60029d356cad0006f1a98118011e8d4bfb4003786a5f920043834b6a3000301a5b36800378d2d9240043868f35a000ff343d230012d9a1e768006f0d0f324008706847a60019e3414a3000109a07c980057cd00f0c0023aa806540001c0401fea005d6002dc14022e000520201128004f85009f280156100213000048200bd000a48500558004ec2802760047f1401050013e020070800af81002640027ca800fc000a41400750015f034e224001c8da710f001fe6d3881800213622c4800e89b1160c00084d7981e003816817e8c6a51e002280b5287800ff35a9418004f9ad4a060057cd5b21e00add6ad9078023d352fc780519da97e1e00d68d4bf09002346a5f830007e352fc0c027c1a5b21e003fcd2d9060013e696c818015f347983c011e9a1e61e00d68d0f309002346879830007e343cc0c027c1a1443c004f8d08dc3000fc68288f00060340f378001f9a00ab5003d08000c9201e6c00008100d9e00474a805f10000224028f800ff02023a5001b7800811200d9e005309006c300490480291002200401458010f12006fc012e8900363006944800d98034a241464a023d100e7c1800354013e01000b7003d06800198003c340009c01341b4e2030027cda71014023a6d3880200b4365f806012f1b2fc0100204d79802403636b5281205fa35a9405008e9ad4a010027cd6a500403e46ad9012058cb56c805012d9a97e048290ad4bf01406f06a5f804007e352fc0102c59a5b20280474d2d9008013e696c80201f23479805012d9a1e6048024cd0f301406f06879804007e343cc0102c59a1440480474d08dc0400fc6828812003f340f30900031a021c3001c05010e0801284806c12023a5402f4200720a01982002889003f0a00ed5001b0901279200bd500144600989200a2100b4890036240b704801b02010214006c100810a0a325011e88000c721cf834002d101481a0004a80200d0002440620683f9140002041ad0680001a00963401f2600c004a710000600080600c01dd10011711a94000010820087300a4422d9000057c0405ac6007f88031e0897e00019e0100cc1801022005f4216c80000c60403306010f841e6000087c080df8c019e100480103cc0002d30201025000fc60021080ca80004740801f8c0b640007804801f94009f1811b80001081007e180ca800051010081280a200013e09007e180438200474201e600020a0401c26006f08009f0805100004f8101bc1801d4100510000d80200da1004a4000920201265003fc40051000018040488200438000f804024ca00488800dd08006c000ae010201080036000ae0102be2809b4400063004699a002d0000b0d0014400058680568c000fc00d44080ee84000d8003780811e90031b1803b410002d0024002029230001b0029d0a004250027c200024005f40408708013e0c031e0800048020d0100021005a4684aad4025b200ea63000078435312023a400006c01401a01be30000540060120001e012e8d018e1801f8200002402130201bc400001800240202a0400b68600001803ea040000b01691a00c0500428600001401fe24251aa011d1007531881ae20000092a360a01a4300000700871200002812e8d0169180000181bf0500fc100000100030501622004b6300000103600a1c4121a5d42487800⟩
def w3 : NamedWitness := ⟨.typeQ,3,[10,10,13],[3,3,3,3],102856,[492,492,264,244,0,0,0,60,0,0,0,0,0,0,0,0,0,0,0,0],unpack 17 283 0 0x2c9d60001e26c9d3000f426c9d18001e265a748001e265a73c001e2637084007026370480070262ce840070262ce4800702402f5400f2a007f81b3b82000789b3b81003d09b3b80800789a5cc1800789a5cc14007899cf02c01c099cf01801c099a682c01c099a681801c09a7cd24030857a8e2c0048500bd31a9a3900f41402f5400f0e407f856a520407b0d5b220402e0d00da0407b1500d8ec0048905d450006b101d834edf0000282400e8498670000a81893700019054c2600054051ee700019011e7b000190901b00000f0597ed8001dc588bd8001dc17998c001ecd00f631a9a30004715a96d000f005a949000b20530230012b352fed000c0052fc9003c004b66d000f0043ced00172143cc9003c03423d3000c054196b000485403c30005a14022e0008a04015600006140105000020400e10010804007e0008a040075001080622c84009e2622c480191040238c00e121a947801bb05a940c01be0403bcc5b21e003a890352312fc780212252fc3c00c2252fc0c03d604b643c00a224b640c01be043cc3c01c4243cc0c03d6242887800722403d44009024036840084040367801c25402fc400842401ad400a3e0064c9006e1002109006de00b495006cf005395006c30041890053100638900522003f8100516003a0900a82000df802e00400d8c019e24006d8001624006cc019e04283940552401554c001aa05090100156001c0d0006f002e9500033003a550002700d51597e02c003a90044325f8060088a40540c02d921a940900e915a940100ec1402e8c5b202403a890352312fc090212252fc0500c2252fc01030414b640500c424b6402008814b640100f8243cc0501da243cc01030414288090072540438b00b8a4043860028940049400d82c01c8500d8240709500122002f4b00721402814006a200288900f41401b0b00842402d54006c2408749006c1404185006c040208900512c0768900511805295005108055890036240ea8900360404689001b04046850a0e50154900018e416bcd001698035d5000254068cd0002440d5150598500008104bc340002500a7340000f0042340000d00e9340160c6a500007a0100023002ac8018d116c8000158040420c020a2007b844bf00007b8100663003e082d900003885018820034841e600004e010106300aa080214103cc00012c04004140ca800085890010502d90002162402c140066102370000080419500011e24144000282240539402582001a0403cc0001a0101a8200a20000da1405394015e300550801440001d850129000129500a0500288001cc2401508003c10021c000160407c14014e2001e840036000270100a2500150800f210006c000a604110d408044001e0c45dc1000630326c04003f000023403d94000d800008d017a4008c0c032c10002d003b4040018c014010001b0022c0403d9401a84005f040004800150100b25008090022e3012b040002400f001068c500369006ae300007819380402c940068400240c0001b00a189006c200005402720400490027e300003c01360404094010a300738800009007701000060071890102500840c0316200000c01ee04008b400684002e2c0000280d509068c50036900000241ab8d0012400000702cc2402210025c3003b08000014006050124500558c014620000030188140548800000801d0501185001d9001d830100880000040340501c63232f082f141057700⟩
def w4 : NamedWitness := ⟨.typeQ,3,[10,10,14],[3,3,3,3],360969,[972,2328,336,486,150,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 18 238 0 0xb1d20000964d8db80004b16c238000259360e600012c9af4a0000964d79780004b16b81800025935bd600012c1a2a20000962d14380004b168578000258b428600012c5a01a0000962cfff80004b167b58000258b3d7600012c593720000960c9ab80004b0648b80002583242600012c190ea0000960c86780004b263e9800025831f1600012c169e40000960b4e480004b256ad00002592b53200012c92d240000962968480004b0477d000025823bb200012c97aaa20009649ef51000a82403f48001caa01cc80017417aa918009649ef48c00a824045c6001caa01cb2001745012a30027c48094ec013e24029010161534f2e000384598670001c20c49b8000e114035a40012c46af20000960b56b80012c156e3000009d2b6e20000605017e90b6ac00041a55b3b00054c2803d284c920002a00a63b8000cf25309800324129816000dd452e1700025808f4b00028e0479ec001470a1f6e00033c90f660006ea487a580037514043b6003cc45b38c000f60ad95a0021db4043b6260460017a152fed0014b9a97e4800d1ad2d9d80005768f35a0021db43ced0019d5a1e64800d1ad011b800360280804001b00403c300105ea035e9002eb003750200ba5004da2003cc0026d0401c2000648a02a910017a001758200ab0003245004ec0072f08021c001e0540105003198200510007815a7112000ba4c45890002eb5a94780156dab643c01218d5b20f009de082430c005b9097e3c0012014bf0f005e26a5f8180537347983c0277821e61e00bc4d0f30300a6e6807a1001992403648004812005d5002f88001992038ba0028f8013a4200dbc005409002ea802d92001b48009f0200d8c00a15501471000a44007981005160050aa801bf009452400dbc01b3120036c001f8108af28003540738cd00027002126d3880c0090265f80600241ad4a0480a50d5b2024090c6807aac5b201401bc481c86c01189097e04808d054bf01405a66a5f802051934b6406001bda01eab079805006f0a1e60280b4cd0f30040a326801c94010e18024e4806c0c00902400baa005e8c0033240288903000a00d84805409002ea802d92001b06009f0a00d8100a14900511808e8480288402852400d8904a292006c280be85001b0801d428457940018e439c6685ef9400020421c06804aac6a5000058e48004ec022090049e116c8000268820189300c66401b9c44bf0000d56080060c2d900009d8480f0c80285083cc000142810220900969103cc000496820a20000168d03cc0003ea6814400005a340510000fa9a0162500648400288400a20001440802d08016088010e000954100a528023d20052e2001b00029704035a400ee84001b00069c082d6d40018c02a8168007e001a53400360037c8a063330211820005a0021c0401cea0003600a920400120073502014750283e20001201605042bfea04f2cc4f45900003c1e22810001b00212680007804ce340066a00004806de04000180049920168300f0640000180a20040000a00849a15cc50279660000129e8b240000502671a006f5000003033312000010024c500ea180282200000106ee8a618aa2f6b22409a40⟩
def w5 : NamedWitness := ⟨.typeQ,3,[10,10,15],[3,3,3,3],54486,[158,478,78,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 15 164 0 0x237048005098b39200142673c06005099a6818014256c88100a09012a300282404a7600a0900da040c626619c0004c1893700013156e9c0000815b5600055256cec0015454c92000170530980023454c0b0002c147a580005c11e7b00017243d98000b050f4b0002c156ce30005455b2b400b3052fed0037454bf240206140763079ad000f450f3b400dd043cc900818500a5400798009e1401c200120500a54005e8009e0401560012050043800530401050029c1003a8005d0400a2002645001f800a31404f31a9478019090358c5b21e0061256c83c0268902b8c4bf1e027c252fc3c02bc94bf03019e047983c026890f30f00af343cc0c067810059400a3e01502401b7800e8101dc8006d200280401b180058900522009f240145800589000540037e01de044595013e30006a808181000270102b5a9409036890358c5b2024076256c805022490310c4bf02427c252fc05027894bf0041752479805022490f301409e143cc0105d4d0059400a2241502401b0900e8501dc8006c180281401b020058900511809f2401442005890036241df24459500063904f8d00024407ed440c500008110d0d6a50000b32413c20096116c800021010184c06c4803ec44bf0000ea04b640002cc502a88035841e60000d6041882014c103cc00048c1051000011240f300026c90288000112405100026c900f9400a2000b1240692006610021c00080103e8800fc400360003f040a8200a510006c000ac10bc540018c004f34003600960103b4c06784000b4049a04001b00204100048044204046303971000090176410e494102cc60f480001e14640404e50028300006c003c900015001c34075300003c09089015540000900ef240001801d0901d4c0d2880000300590404e50028300000a003c90ee54102cc00002563724000070070d02ecc0000141b6140665000003033490000080742407530000010e8c540c88eb80493100⟩
def w6 : NamedWitness := ⟨.typeQ,3,[10,11,11],[3,3,3,3],2613,[26,16,6,16,10,0,0,16,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 11 72 0 0x24dc800141935700050648b80014100c8921300021643a80014190cf0005063e98001418f8b00050655a80020195658005064b760014190558005063736001418b458005165a7600201969d2005064b448014190492005263704801418b39200506262000141896d00050622f600285011b80015404020005500e5800214032a0005500540079800804017a0015588b120100404a88005500f420015403648008100be200154015001b4802010052200555a940900a90f301400a423702003506540800d404a460055010e18015403606008500bd180154015001b060209005118055406116c80001c106484bf00019147980001410f30002a2400d8001350018c08f540009002950001e08f540000c029500002443d403d000005022900000c075407d00000107a50214080c90c890c43220⟩
def w7 : NamedWitness := ⟨.typeQ,3,[10,11,12],[3,3,3,3],924,[4,4,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 413 0 0x1669800041b33100020d847000116c1cc0008b5c0c00045adeb00022c9fc8001064dc80008326ae0004192b500020c917000106484c0008322e20004190ea00020c86780010640b4000831f4c000418f8b00020b4f2000125a72400092b568000495a99000249692000104b424000823be8000491dd900024d93ac00106276a00082025028ea8011a025003ca80282d4d1c808508f4e404680b400f0e4102b5290202342888100aa01b40809504a800358825175b400022aa66000125491000082a200000454fbc00060a73c00011534d00018a3018000491584000248a200001044bf00018a237000045107400062c4c400011625b40008b12a40004989370002080886af200022b56b8002156d580008a9924000894c7700020a613000525302c002125c64000852e170004287e90002243edc0010a1ecc001010f4b00080877d0001243b7c0008a1cb0000c90e3d0006485e80001142ed4000920110252000082125a0008900900d800004106a50004482010001040f9c0008a02f400049015f00022cbf6c0021622f6001831169000c56a68c0046b52da00115a9490010a03116ce30010200b16cad00042043130230018a97f68008d4bf2400a296cda00104b6490008a3cd6800410f48c0062879da003343cc90028a195d800450a26c00228134005811e98004508de4002283cf60011419590010a0a518004d0516c004681f26004340f390019a051d8009501464006280786002d403060008a03d002eb0010a015a8005500a4400428049200154022e0008a01128014101a8011002130004200f3000410070800428054005e80022802ac00354013b003ca0082801450038400c08019e00104009900102003a80195a710f0044c4589004040463528f00305a943c0202d4a0c00416a5030086ad90f0030406625f8f007052fc3c038297e0c01814bf0301e096c8780404b640c01123cc1e00810f30f012087984802343cc1803121e60603c101281bd9800490dec900648510f0025428824011211bbc005508dc9006a83cc480224195240192079860089014430040806cf00254036180092017ac004100a2300248043b0020401b8401aa00da40041006cf0060803630022401b0c021200a440041005160044801b78012400d8c03920037e0081001b60080800d98070422a0590001aa0226800c7807b40030c015a0016e02f50007b005680037806540015c00ea0009601150003300e68001680454000a8025a0004e040da71018022d3880a02165f806008a0231a9409048ad4a0280856a5004082806c5b2024052ad900a04152fc09068a97e0281854bf00c062a5f8020a34b6406011a5b20281452d900806296c802071479805020a1e60281850f300414280540a200c024846e02015402a03cc06012419501008a0a204804505100c02481e61201140f301008a051018055014404022806c1203d403602008a017a1005500d001444810500870802a803616011409a003612022401b06009200d828085006c0804a80360203540144b008a00a230049005108044828800362401280c8003604062800d8a0124006c201aa00360818906280c40336000c723f1400631009a0016a8055000b4404a80036a0234001b100ea00092805500026403680012a06340009301da0004881d50b28024000081029a0003c80550000f407a80005e00b400029012a0001300950000940aa80003202d400015026a0000880b500003c07680001c00d401a00001a08369c400038af3000004100900211a9400030204200822d900005040a402044bf0001009e6000010408400c42d9000040810802883cc000101029008103cc00040219500008900a803202d900018a0320237000102022019500018a052004202880002040a4014403cc0008080c8020805100008102100510051000282011004a4001020150044004400a20002080480108010e0008101280220062001b00030402a00c801880036000c102a80940116000c60a90402601c4000fc004080c4000d80080805002180b10002d0050201300e200036005040e2000240030402a004c0a8800048020101980004201010aa805400a61dc80001e094080540001b00c480cc03100001e01c10410000120241012801400a4000030060404a010c059000006034100002c0e28354012000004836d0110000038145011800002828501a8042000003048a0000101850198082000001060abd220c20ac0⟩
def w8 : NamedWitness := ⟨.typeQ,3,[10,11,13],[3,3,3,3],2734,[16,16,7,5,0,0,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 11 129 0 0x95658002864ba30004192dd80010641830004190558001063736000618b45800186c9d600121b274c002865a7480081969cf002264b484004192d120010641284004190492001063704800618b39200186cee0600c5b3b8100316cee020185b3b8040116ab7020025a85408009673c0b00c59cf01803166eb0b00259bac18009669a0b00c59a681803166490b00259924180095dbe050085690c280325a430400c959dc2800a56770400295898080094e8e0500852c4c280324b130400c91d1c2800a47470400291bd80800962323001c588c200010622f60030188bb4002040d11a9a30012188b21003a411a1a9478032105684bf1e00d040368400e900bf10038401b8400e90053100384006a80bd597e02c0315a940100a54bf02406252fc0102c52d902c00a4b640100c50f30040b142370500e508dc08052400d0022023701020506541403941950201450654040a940f30500a503cc0409940510500a501440409940360b00e900a800bd2c011401b0b00e900512c03940063913d50006d800d40008114750000bc025402916c80000a100c805e44bf00005043cc00060503cc000e2405100028500360007d427d04d4005b0f7900063043c1000b402d1405d0000900d051e5404d0048c0001e0e6840003c034905140000300924135003c0000090a2d02c800001c0494000050ac90034058800000c15140f301ba000001074501f40110078cba6895c40c40⟩
def w9 : NamedWitness := ⟨.typeQ,3,[10,11,14],[3,3,3,3],700,[2,4,2,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 239 0 0xf7a88012403ca80254f7a460125e6639011409400f0e41057982040e900da0409501d0006b102340486af2000215b56000a55b3b000214c92000254c26000c94c0b000451e96000451e7b000450f66000450f4b000490e58000490e3d000416a524002101316ce3001153023001352fc900494b6490009402c1e6b400650f3b400850f3240125011b8002501008002100f0c007500c18003501d00c400bac002100a4400410089400450084c002100d001e6002140540070800850250017a0009404400558008103d0013b00204010500504044003a800c1003840245002640141001f80105001d4024188b1200816a51e00495b21e00c95b203004900b01484bf1e00214bf0600494bf03020d2d90f00811e60f00690f30f01290f30600810f303020100d9e0055008760049015001b48012401b18022401b0c01540540052200490051600890036f0041003660089003630189001bf0041001b600c9001b301890e50006a80d34002dc0954001bc01340012c03d4000cc04d4000b400d4000a801b40009c0dd402c6a50240e56a500404d01b00485b20240654bf0242054bf0041492d90080251e60140690f30140c90f30080650f300414900d82405502d006800a22404500870804901d001b0902a4054006c18049006c0809501500480051180450051080c9003624249003614045003608095003604155001b14045001b080c9001b041450a50006391334002d101b40009900d40009503540009201340009104b45b40530000811a240002600d40001101540000d03b40880111a940001040c802116c800030410805112fc000404b640004140c8019079800038412804903cc00040432a0001140c80b640004108dc00085065400085042014400011409404200f30002140a200052410801440010501d00288002a4021c0042409404200440036000410520084001b0004107502ac0018c138100144014501b0003f00504003600504384000b4028102502040006c01410250084000480201025050400024024111500cc4c200007860040006c035400048010404c07200003c06040d400009014103d00c800006010104d004c0b200000c060431400002428d00001c1090130108000014145025004c04200000303140740000080c9035004c0820000010415d48dc108c0⟩
def w10 : NamedWitness := ⟨.typeQ,3,[10,11,15],[3,3,3,3],6394,[24,66,24,42,0,0,0,42,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 12 74 0 0x24dc800120c9ab800249922e000483242600090643a800120c8678002498fa60004831f1600090655a800120806124b760018080612415600180c6e6c001818b458003032d3a4009065a73c0124806224b448018080622412480180c6e09001818b39200302edf03006156260600c29d1c0c01891bd818030a196fb0061622f6001e0c4589009c96a51e0015200da400c2401488018496c80c0069006c18061200a2300c256c8000302843200ac897e0000d84798000302831a03cc00069281e60009c9014400138a006c0024545ea8030c2be2000c608101047a0005a0184d00048003ea11d4000240538a53f406c60000f03f010000f0211200006067d436e800004875340000701ba80000a2285027a000006174900000806ea061409c40000021d4509067652278883e40⟩
def w11 : NamedWitness := ⟨.typeQ,3,[10,12,12],[3,3,3,3],316068,[1704,1704,840,852,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 18 419 0 0x5a4800000616d1d4000030b4d480000185a68900000c2c9fc800006064f78000030326e40000181935700000c0c95a800006164a68000030b245c0000181921300000c0c8b8800006064558000030321d4000018190cf00000c0c81680000606404800003131f4c00001858f8b00000c2b4f200000615a724000030ad1400000185688500000c0ad5a000006156a64000030ab2e00000185595500000c0969200000614b424000030a57c000001852bc500000c08efa000006147764000030a396000001851c9500000c0c6e6c00006362d16000031b1b82400018d8b3920000c6851d5001aa3414aa800d51a019e4003ca801af032fdb48000cd97e4a401b06b5347200d53423d3900d51a07c9c80354d02132001e1c82b205a7114400066d3884200d835a9481006a9a11bc0806a8d03ce0401aa681099000da04121c4a7de0001aa3534d0000d51225f80006a8910740003544d3cb8000ff169d1800012034e560006a8598670001fe2cc0b000024165fec000d50b12da00003c589370005464b5790001b905ab5c001548a9924000aa414c7700020a0a61300047705302c001ad125c640003f012e17000552287e9000354143edc00082821ecc00148850f4b0006b42872c0001a42401864071e8001b0143450000d20a19f20009cc50b7f0001c8084a40001981424b4000618a12240006905088b00000c283f48000cf141b00000d20a0d4a00030c104020004da081f380019e040b64000648a05460010e0501b0000348280bd0001a404057c000cf132fc9000018d97e240000c6c45ec000060622e4000019b11690006c016a68c0084c6b52da000d835a949000031ab671800360d5b2b4001b06a60460035735301a000049a97f68006c0d4bf2400510696cda000d834b649000031a3cd6800360d0f48c00012687a3400009343ced000d81a1e64800a20d0cb10001d16851c6004263423d3003511a11c1000432d08de4006a2683d62000c9341e7b000b4da0cb58005d6d06588004356832b200214b414a30022bda0a2480033cd03e4c00ee2681e7200420340a3b00171da029e80042cd014ac0055e680a3200420340306000d42201aa4002eb000d00a01488000181008b80039c08044a0034e140320800426001b814017a001ea0200ab0015f05004ec00d2c080264001a4040105001bf0a00708013e01002640006c0800fc000301400750027c0b4e20c00018da7103005046c4589000060622c3000019b1160c006c016a51e001b06b5287800d835a940c01411ab643c00360d5b20f001b06a5f9080009352fc7801ab9a97e1e006c0d4bf0300a08696c87800d834b640c01411a3cc1e00360d0f3210001268798f00285343cc3c00d81a1e60601410d0decc000cf68510f00426342377803511a11b8c000a8d08dc3006a2683cc480049b419524008f5a0ca8c00516d065430027f68288f003d6b41440c00679a079bc01dc4d03cc3008406814448027f340513c00c49a0289200cb4d01443008406805f1001be0402f5801a91201aa40028f800da0201446004201008760039c480439804502401b7801a41200a440122810051600c3c4801c0801a4040a088001bf001920400dbc027922006c6017e81001ce002044800df801aa44006d800181200366017e8109f020158830006a80354020031e006b0d000c30001868005b80246340010800d61a0006600b20d0002700a046d3880c001b369c40100139b2fc030006cd97e004004e6b52812050435a940200679ad4a0080744d5b20240a266ad900a01aa352fc0904fe1a97e0280a14d4bf0040c00696c80400cf34b640100e89a3cc02806a8d0f3014050a68798020600342880900d51a1440180078508dc2401b06846e02027c341950100d21a0006301440900d5120798480048d03cc040522680a21200cf3405101013b1a017a100690900cf2001444800185006c2c05a0880361402d02401b0901a11200d8280d509006c080348280360204f8240144600c90a00a2100cd8900510403482801b12083a2400d81041d0a00361006005001b04107428351140777200031c89f48d000b4404906800364007434001b101a11a0004c80018d0002540028680012204fe341a88a03bb900002044c30680007a011e340002500d21a00008806b0d00003409f06800a9000d2194e20001a40101a42001a4325f80001b90201b331a9400034e12034840034862d9000087004068480111cc01a710034e112fc00041d0200f630033c40067842d900009b4080d09000e4183cc00020b8101a12004f23009f02079800088804000c600f0c80b640008e2280690c08dc0003600806c0c06540003300815b480235880a20000048100679806a8200d50201e600019e04000c601278801d1080510000678102221802e22003cc200a200033c0402f4200948001d40402f4400870001d4040360800698800dd080144000030100ba08010e000e101027f2001aa2003542001b0003600401808005e88013e080036001b60101a728173440173461e39040018c16cf8080c1900016800db06800a2001143406a460007e004fe1405a680006c00108140fd28021f0c000b4003e40815f0c0006c006d8080024005cd4414c48014d0c00d808000480285010183200004201b60d01a728173440173460000f0b14e040006c008a1a0002a013f0d0049a000024016209039da0087c300003c01a702061e300002400c3120504400001800c9120b5e400a68600cd880000300d2c080031000002c08c4680031000002808c468565940285200000484290d00d21800003813f8501b6200000281398d001b2001923016a4400000609f6140390800000402f4140a38801398c026d1000000821185001219695021d67c20fde00⟩
def w12 : NamedWitness := ⟨.typeQ,3,[10,12,13],[3,3,3,3],841,[4,4,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 482 0 0x2d24000126d1d400106d16800116d0fc00116cd3000106ccc400106907000106900400106857800126850c001267b58001267aec001164fe4001064f78001064dc8001064d5c001064ad4001064a680010648b800106484c0010645c40010645580010643a800106433c0012640b4001064048001063e98001063e2c00105a28000125a2140012565c000115655400114af8000124af140012472c0001147254001268d5800104180300094396540125e66a800c428ea8010405000f2a002101c1e663901b56ce39014433034011423d39021407000f0e41056a520408d01302378101240b000da041a90850006b107467de00012678d0001258ff00012585d0001257bb0001255330002154910002254400002253ef00042539e00012534d00032492d0001246030001045610002245100001244bf00030446e00012441d0003065fec0010626200012625b40012625480011624dc00115abc800205ab5c0021532480010531dc00125309800325302c00414b8c800214b85c002243f48002043edc001143d98004243d2c004143b7c002243b10002243aa40022439600022438f400224366c001140480d1400085012033e4002142f40001242ed400124048094800045092d00089091200089074700045012004406c00004106a5000c505460004501101008003040f9c001840af8001140a8c0012406c00009406540009405e800194057c001865fad002165f92003165f890021622f60021622ed00205e663001340900231a9a300295a96d0060409004313023001140904bfb401054bf4800c54bf2402012d9b401810f3b401810f34800c10f32402110cb1001c50caec01050b6ac004d0a26c004508f4c004508e2c008108e08002508de4014507ac4004501301e7b0011419a100214197400504196b007141962001141959005141449001140f4b001140f39009340a3b004940a2900094052b006140ec01464016100f78003100c003c300114037200094030600094029100514022e001c40225006040240084c00410079800450070800a5006e400d1005e800450055800a5004c80041004140111034000e100614009900344007e0028400750090405088b120081014222c1802041306a51e004d6a50f004d6a503008902400285b21e00815b20f004904412fc7802a52fc3c02252fc0c0524b643c0144b640c02247983c01343cc7803243cc3c02243cc0c052437b30022428878013428824012404c08dde018908dc6004108dc3014907989004d0654900c90654601490654301c905109008105103008d03cde014903ccf008103cc301c90288900890144900890144301c900da1004100d9e007100bf1004902a0028f80204028bc01240288c0224021fc0124021d800a4021cc028401b84012401b7803c401b48012401b180224014c4012401488010401458022400df806a400dbc054400d8c0644007380124006fc0484006d80244006cc06241741140006a808b40036c00b40034800c40030c02c4002e800b4002dc0834001bc04340012c02b4001080834000cc07c4000a801b40009c0d465f80602265f80501141506a50240496a50140496a50041115b20241715b20140d101c020c4bf0240c94bf0141514bf0042892d90140492d90041091e60140c90f30141510f30042890dec100490ca80808501202880301142370103141e60301141950101341440301240f30901240f30104240a20901140a20301240510902240510301340510103140360b011403609014403602009402f4b012402f4200a402889022401b0b012401b0a024401b09041401b05022401b0201a401b0103240144b02a40144a03940144601a401445024401442032401441031400d89079400d810624006c20124006c1061469411402ec0018e4e45000b4416d0006d80510006d40d10006c80910006c413100049402d00048402d0002641110002541d100024c14d0002480910002443310c5031000020460d0000f410d0000a802d0000a40710000980f100009410d00005403100004408d00003c08d00003418d01225f800060402479800002103a01446a5000021014008804116c800060405008201444bf0001c13cc00004104200c42d900008105201041e6000101013018806103cc0008041080b64000c503102370002040480110195000304148031014400010418805100f300030404805100a20003041080610051000404090012900045010e000c1014008800a20008501400640087000a103400a8021000d8002840300420044001b0012109503d001b0006304d940900430005a00704003f0041405005100036005041500430104000b403410210001b00a04130041000120070415003302c400024040104d029007b00007867042080001500c10001201c904400ec0b200003c0404288000090101052000018050409003303c800003020101400000a052437402402cc000026bc9042000007031405001b0148000014105014006c0520000030914050000008105034006c0b20000010615ee87e932a0⟩
def w13 : NamedWitness := ⟨.typeQ,3,[10,12,14],[3,3,3,3],2184,[12,12,6,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 277 0 0x3ccd5001b5a9aa800da1475400cd00f2a0080bccc7201b428e3900da11e9c806d00f0e4242b5290203352fc8100da11bc080cd03ce04036806d0217269e5c001932ff6000c5893700064b579000195ab5c001929924000694c2600090a605800614b8c8001925c2e000c50fd20009087b30007843d2c0030a01a03960000ca1c7a001290d1400064867c800494252000192125a0006106a50003480bd00048622f60025af331800cd6a68c0066b5292003356ce30049ab656800cd4c08c00c6a5fda004b52fc90055a5b24800cd1e6b40066879da004b43cc90055a033028e30018a0a518012d03ce4003680a32001b403c30030a01950008100c1800a2805d60020402910018a011700045008940062804140061401b90030a00bd001050055800e28020a0040400e100b02004c800c1001f800e2800ea015069c41801931160c00c17981e00f6b528f00935a943c00dab643c024d5b20f0036a5f8f00db52fc3c019a97e06012d2d90f00368f307801b43cc3c019a1e606012d0a21e00f6846ef00c342370c019a0ca8600cd0511e00c681e6f00db40f30c025a02886012d00be20060805eb00824028f803920144600890087600c4804398032401b78031200d8c00c90052201448028b00f2400df80792006de0241003630164800e700224006fc04120036c0209001b3016484940da0003540a0d0019200268005b80d34001bc019a0008401cd0003300c680016803340009c099b4e20300c97980240c6b528121235a9401019ab6404830d5b2014066a5f81218352fc05025a97e0082ad2d90040668f300a03343cc05025a1e60082ad0a2024066828812031402f4200920144480c5008708044803614041401b09030a00d828185006c0802480360209140144a018a00a2301c9005108102802882032400d890692006c083c9001b080a4800d820f243ca05501e180031c8305000b440e6800362053400099019a0004a818d00024c0c68001220e3436a06d000020488680007a023400026009a0001280cd00004406680001a09340964bf000092406601886a50000c0806c0790b6400024103180f200c225f8000f0409616c800092403603081e6000180824c07901e60003c1031016c800245019811b8000c906540012083080510000c2806c06100c100f300018204b006401440006140c600c804880288001810210021c00081029001440010502100310021c001020b200c2001b0004041a4000d80080436a061012180031835450016801c6800a200734003f0061a001b0024504a01130002d00d8208301820003601e0402602440004803608250089818100009010821550548054c0001e24c08000d802341060000a80324124000090030412803cc09100001e018100009018684880000600608250071818200000c060200005804d0000281068cd404a01e30000099612033000007048a00002834d0398092000003090a00001030506980f2000001078b7d22e826840⟩
def w14 : NamedWitness := ⟨.typeQ,3,[10,12,15],[3,3,3,3],1048,[8,8,4,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 199 0 0x11b82400498b3920024b52902013423781009a01b4083890328003588191a79700024c49b800205ab5c0008a5c2e0004597e240066ad95a001152fed0018a97e4803851e6b40020879da003043cc900702079c8008d0146400428045c00314020a0028a00ab00045003840102800fc0060400750040311624004988b0c0024808888b060040b528f00125a943c0092d4a0601095b21e0026ad907801052fc78019297e1e00c94bf03014096c8f00134b643c009a5b206010d1e61e00248f307801243cc78019a1e61e00cd0f3030144846ef006240f378031a0147c0089008760040804398012401b78021200a2c00c90037e00e0801b78022400d8c02120036c0049001b300848394092000354038d000b70126800378033400108049a00066034d0002702c6b5281204256c805011a97e0483894bf014064a5f80209247980501121e60280c90f3004126851012021402889011200d8480c9006c14044803602052401446028a00a2101490036240e2801b020824006c201920036082090c281040106000c722614002d1045a000d882ad0002640b680012a0234000910a5a0c501880001022c340003d019a00008812d0000340f6cbf0000b25a9400049201301042d900005040c603884bf0000e096c80009247980007120630204079800050406405b20005142370002120ca80010905100012482880288079800041028800124818c0410028800081010e000648051000524021c002120920022001b0002040e4000d8004042ca04100018c0086834c0016800a0800a200334003f0019a023000360010a07401a60384000b40120804c0788000d8038102a0111000120048209401a604440002403a08490079871200007840820003600cd01980002a02810001200a48250059807200003c050205301040000480404000180592084012605080000301008094029800005014908a803402860000129c2404600000e072412600000a07240a603c800000c0828090000008084828c09100000081450098732204230c0⟩
def w15 : NamedWitness := ⟨.typeQ,3,[10,13,13],[3,3,3,3],11514,[80,80,36,58,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 13 139 0 0xb34c0002c1b3310002c1a41c0002c1a4010002c193f90002c193de0002c193720002c193570002c192b50002c1929a0002c1922e0002c192130002c191710002c191560002c190ea0002c190cf0002c1902d0002c190120002c18fa60002c18f8b0002c1a356000a019570c002c195658002c195634002c192e8c0058192e680058192dd8005819060c00581905e80058190558005818dcd8002c18b458002c1b275800a01969de002c1969d2002c1969cf002c192d210058192d1e0058192d1200581904a1005819049e0058190492005818dc12002c18b392002c197f2240585a711a405898f0400048188c8c0058188c680058188c2000a0588bd80140188bb40034508f4c0130588b210058188b1e0058988b1800a0988b12014010a21e01f490b32023778016041952400ba4006a80a5452fc0103424b640100b143cc010341423702010a42370101ba41950200e2419501019140f305012240f3010362405101015140360b012240360a0121402f4b0122402f4a0121401b0b0122401b0a012140144b012240144a012140063909544001ba04d140008107f440002f01c35a9400004056c80002c441d1001f2004844bf00007012d900001111e60000b1107b4008c80f300008c50b6400064508dc0002210510000b29063a00f300020140a200019140fa80144000c650036000d910705075100018c0074d04bc0002d009e1430f0000240068507050945001d30e0080001e0ea410000f026b100003034310625008500ba30000093d52400d4002c00ac800001c0ac50000143a0900e50085007820000030471420cc08b200000108b1404f007f316288dad111ec0⟩
def w16 : NamedWitness := ⟨.typeQ,3,[10,13,14],[3,3,3,3],739,[4,4,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 10 407 0 0x1647c00049b1d200024d8db800126c3e800093611c00049b07300024d7db000126bd28000935e5e00049ae7200020d703000126b7ac0008b4d4800045a68900022d337000106994c0008b483800041a40100020c9ef0001064dc80008326ae00041929a00020c917000106484c0008322ac0004190ea00020c8678001064048000831f4c000418f8b00020b4f2000115a7240008ab568000455a99000229692000114b4240008a3be8000451dd90002286cc60011434b30010a1a47800450d11c0042d402400106276940082140b80049077dc0024bccd5000b5a9aa8009a00b028ea8004201e5400c198b824024cc4e920225e6639011a0431a9a39010a01e1c814579820403685110201b4066046f0200a40368103920850006b10362a99800041524400022a8800001253ef00018a9cf0000454d34000648c0600010456100008228800004512fc0006088dc00012441d00018b4fd000045a7cd00022d3d90001069e5c0008b131000041896d00022c4a900010624dc00082d5e4000896ad700040a64900012531dc0008a984c001054c0b000609719000224b85c001021fa4000490fb70002287b30004243d2c0018a1dbe0004101101cb00004501101c7a000450bd00002285da80011402404a400011424b40010a01201b000008a0d4a0008104020002281f380010405e80008a02be000410189117b000416a5b40042b52920041404600645b38c0010ad95a0041401626046003852fed0030297e4802852d9b4004296c920040479ad0021a1e76801850f3240140865880031428e30009a144d80045079ec0022832b200134145b00102079c8008d028ec004280a320023403de0008201e18004100ee800208069c00114029100142011700065008280022803cc0010401dd0018200e1000c5006e400728024006780060802f40038401710010a00ab001610041400a2801d40010400e100542004c801e5001f800e0800ea00a869c44800931162400417981e0026808c6a51e0054b52878040403625f8f003a52fc3c020297e0c01014bf03010496c87804043cc3c02021e60c00890f303010486f660052437b2400921443c006d011811bbc002908dc90024846e18033419524009a0ca8600cd03cde001681e61807340510c039a01b3c004100bee00208051180504021d80092010e60181006de0020803690012401b18011200d8600c10052e00248029100104014580112006de0109003630124800df80324006d8010200366024905e80d401e6000d502d840063c011a00186016d000bd00868005d006b4002dc079a000de012d0004b00868001980c34000b4035a0005401ed0002702b6d3880c042404601886a5024052b5280a0115a9401018a04316c8090092b640280c5039800a12fc09024a97e0281494bf00412696c80a0114b6401018a3cc0280c50f30140a2879802091432a03008a012028803008a01201e603008a0a201804903cc24022814406011404a4a009201b05008900d808014805e94022402f42004a014448065006c28044803612031401b06005200d828089006c0803480360203240144a029200a2300e500511407480288404a4014410252006c481a50036040c2800d840124006c103120c500e8000c721234003f1005a00169806d000b4407680036a0134001b3005a000d880cd00026405680012a053400093031a00048822d0c6812c000081061a00020804d0000f40f6800052033400026019a00012816d00006402680002a053400011039a00007814d00003806680001a0db5e60000082022003235280005840c400445b20000c08208030897e0001c13cc000020808803085b2000041009804200820f3000040410401840f30000e080c80b640008280c808dc00040808806540006081080510000a281480288079800101019004100a200010203200e200a20004040240044010e0002080c801080144000210150010e000a10310021000d80014201a0082000d80048410a01900018c0126800a2007141220007e00704003600382014007603c4000b4018080ac0508000d80341058800090020103181610000900682095021820480001e0cc08000a8040402a0288000120020810c08100001e02c102100001202010128014014400003007040660548000030200835401200a30000092812032000007020a01b004400000a0914066018800000c0e28148000008022806c05100000083450058252209219c0⟩
def w17 : NamedWitness := ⟨.typeQ,3,[10,13,15],[3,3,3,3],2887,[26,26,11,21,0,0,0,21,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 11 122 0 0xa41c00050690040014193de0005064dc80014193570005064a6800141922e000506484c00141915600050643a80014190cf0005064048001418fa60005063e2c00141a35cc005168d58003e5a34d00028655960014195634005164b9a0028192dd800a06417a002819055800a063748000a58dcd8007863238000a18b4a0002962d16001e18a060002865a7780149969d2005065a73c0141002892d1e0098405a24b448012100289049e009864124802818dc18002a63704801e18c7d8002862ce6000a98b3920078627d6000a189da50018662e0900650028898800020400a0019225b40002188c680048622f60032588bb400b8622c78028188b180122622c4807c188b0f00625a940100654bf0041324b640100690f3004131423702018908dc0408a419502018906540408a40f30101a501440406a40360a016900bd28059401b0a01650051280594001ba028d5b20000c842e2009112fc0001c102e81e6000010431a03cc0003250b6400061414400018503cc0023140a20001890308014400171400d80042919141250034c32a40018c0f304002d016450006c005044a4000090160508d420d002ac0001e0e80408c044200003c04610fd0000030403422500cc0000090f6d042800001c0d140000512890bc800000c271424302c20000010ca50bccf30884440cc0⟩
def w18 : NamedWitness := ⟨.typeQ,3,[10,14,14],[3,3,3,3],585390,[1560,4236,558,780,222,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 19 223 0 0x2c7480001bc9b1b700006f26c2380001bc5b07300006f16bd280001bc9af2f00006f26b8180001bc9adeb00006f168a880001bc5a28700006f1685780001bc5a14300006f1680680001bc59fff00006f267b580001bc59ebb00006f164dc80001bc1935700006f0648b80001bc1921300006f0643a80001bc190cf00006f063e980001bc18f8b00006f05a7900001bc569c900006f25a2800001bc5688500006f156ad00001bc55a9900006f1565c00001bc5595500006f14b4900001bc52d0900006f14af800001bc52bc500006f1477d00001bc51dd900006f1472c00001bc51c9500006f15ea6e0001bc53ddb80006f15eaa88001bc93dea20006f2402f28008b817aa918006f25ea386001bc53de918006f24f7386001bc5012018006f14045c601404500bae4022e1404aa6001bc90129d8030c2403681074a0900a40422d4269e5c00006c5986700001b2624dc00006c96ad700008a056d58000c9695b3b0002d31532480000d294c2600078015302c00193812e1700008a047a58000b4c51e7b0002d3243d9800193850f4b00064e056ce3000690d5b2b40049235302300099cd4bfb400555352fc9002424d1e6b400492343ced001554d0f324009093404020002701007bc400bac00c6904025200073c101be4400798000d20401c20004c41005e800e55140156001eec1004ec004b214010e000b2850041400dd20400ea0003ec500288002ca14007e0003ec55b21e001a4356c83c01248d4bf1e00267352fc3c01554d4bf0600001b52fc0c01170d1e60f00492343cc3c01554d0f30600001b43cc0c01170d00f4200426040ce120028f8014041008820039e0406f92001b48011701006c6002ec040b1f200148801b00100516009760400df8019b4900b34800372003870400dbc03ab8100366002b60400d8c000d89001c20065404006fc00a5c1001b6002b604006cc000d8104e614001aa02346340009c03014d5b20240135356c80501248d4bf0240a3e352fc0501554d4bf0040909347980501248d0f30140555343cc0102424d00a2240ae614021c2000e45006c24022e1404922001b0600a745006c080570140144602bdc500510809382402d32000d8903ec450036140768141eb1503441300063901f5050002440502341eb15000081145a4d0000340347340055b002d611a94000131410014ac01f5c801f5c45b200007d7040132300c69200c69112fc00031a4100156c2d9000079b14080d20081010798000203410414c801be440f300010530414400000e4d03cc0002d6340a200000e4d01440002d634033c2006c61002880000e41001c8800c24400870006c00403d120058c1000d80016a4100b58800c304001b000924040c6c500063008b5cd000fc00279340036003528503748c00e884000b40140404001b001a28d000480197d1428fb1000090091501031b1408b5cc0001e0c3122400054009e4d0001200d4a240c1730005d200003c071e81000090068a3400018065f41096d88000030279904189c5023b531045b200000954ffc501da0c0000140345240000300f20d0000080153241713200000103a74522134852d7c4b5df40⟩
def w19 : NamedWitness := ⟨.typeQ,3,[10,14,15],[3,3,3,3],11190,[42,114,32,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 13 136 0 0x45c601a1404a76015240368101b24006b1057369e5c0001253098000e256cad00070479ad00070400440079800a8100708005a500110017a002a0401560016940105001b1400ea00209400e1003784007e00208400750037856c83c006252fc78001252fc0c06c247983c006243cc0c06c040e8800a3e00a81006d20044900522004410037e012410036f00e490036600289001b60090909250006a808234002dc05c34000cc0aa340009c10cb56c805006252fc09083252fc0104a2479805006243cc0104a14178800a2240145006c24080501a2001b060151401b0200e940144602f140144200e9400d8908ba400d8503314006c200114465404e30006391681400091071343294000204618d0000f4014d000034108d6a50000a4900c3017c8015116c80000b0406cc06c200d844bf0000d812d90000a41030207980005b04030c019201e040f300015810b6400058505100006c903cc00114902880006c5014400114502c20028800121403e801710021c001784102802a1000d8000884172800b10006c000b84331401530e2440018c17501000d80228503cb05204000b4014410006c01b010a910001200950474040002403d8106e500007810f340006c01434054c00015009490001201309053302a080000f02181000090338900006032c101a30518800003036410c6503e4c0000255945005300000701c140fec05e200000500414000030a5240000204024032c0d020000010771733882e311e9c0⟩
def w20 : NamedWitness := ⟨.typeQ,3,[10,15,15],[3,3,3,3],507,[3,6,2,4,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],unpack 9 60 0 0x24dc8001064d5c0010648b800106484c0010643a800106433c001063e98001063e2c00106559600106558d0011402492dd8006100924156001863736001062d16001065a74801065a73c012402892d12006100a24124801863704801062ce48010622f60021622c4803240445b200006108212fc0002947980002943cc000aa40f300041405100041400d80032449401b0006303084002d01014000901c9449401b000078308434c0000f00c107500000c15a429400002430d00001c0c90000143490a2000003029400002011424800000436507b20688190380⟩

end OMA.Reid.M2.CaseCheck.Kernel

namespace OMA.NB
open OMA.Reid.M2.CaseCheck
open OMA.Reid.M2.CaseCheck.Kernel (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20)
open Classical Finset Function Fin.NatCast

def leafWitnesses : List Kernel.NamedWitness := [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem bench_all : ∀ q ∈ leafWitnesses, Kernel.checkFast q (Kernel.groups 3) = true := by
  simp only [leafWitnesses, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> decide +kernel

theorem leaf_shape : (leafWitnesses.all fun q => decide (q.kind = .typeQ) && (q.special == 3) &&
    (q.floors == [3, 3, 3, 3])) = true := by decide +kernel

theorem leaf_names : leafWitnesses.map (fun q => q.names) =
    [[10,10,10],[10,10,11],[10,10,12],[10,10,13],[10,10,14],[10,10,15],[10,11,11],[10,11,12],[10,11,13],[10,11,14],[10,11,15],[10,12,12],[10,12,13],[10,12,14],[10,12,15],[10,13,13],[10,13,14],[10,13,15],[10,14,14],[10,14,15],[10,15,15]] := by rfl

set_option synthInstance.maxSize 100000 in
theorem leaf_cover : ∀ a < 16, Nat.testBit a 3 = true → ∀ b < 16, Nat.testBit b 3 = true → ∀ c < 16, Nat.testBit c 3 = true → a ≤ b → b ≤ c → a = 10 → 
    [a, b, c] ∈ ([[10,10,10],[10,10,11],[10,10,12],[10,10,13],[10,10,14],[10,10,15],[10,11,11],[10,11,12],[10,11,13],[10,11,14],[10,11,15],[10,12,12],[10,12,13],[10,12,14],[10,12,15],[10,13,13],[10,13,14],[10,13,15],[10,14,14],[10,14,15],[10,15,15]] : List (List ℕ)) := by decide +kernel

theorem leaf_edges : ∀ x y : Fin 5, (y != 4 && (x == 4 || (x.1 + 1) % 4 == y.1 || x.1 + 2 == y.1)) =
    (Kernel.edgesOf .typeQ).contains (x.1, y.1) := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem leaf_main : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
  unfold OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H4_R1.H3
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

theorem OMA.solution : OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R2_H3_R1_H3_R1_H4_R1_H4_R1.H3 := OMA.NB.leaf_main
