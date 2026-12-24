module

public import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.Mem
public import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.Entries
public import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.Cuts

/-!
# `coords`: the facts its cuts carry

The function builds the tuples in order (`i`, ghost 23), each tuple's coordinates in order (`j`, ghost
27). Before tuple `i` (`POh`) the result so far is the `i` tuples done (`Outer`); inside it, the tuple's
buffer and its first `j` coordinates (`Tup`). A form's terms are handed out as `BTreeMap`'s `Iter` hands
them out (DyingNext's front, which frees nothing here): after `k` of them (`It`), the coordinates of those
with a nonzero coefficient so far are `csTo ts k`, none yet in the first phase (`It1`), a `Vec` of them in the
second (`It2`, `VecSt`).

The cuts' facts follow; the frame's words and the ghosts' meanings are `Cuts`'.
-/

namespace ProverAsm.Bus.X64.LayoutOf.CoordFromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutOf
open ProverAsm.Bus.X64.LayoutOf.DyingNext (count frontEdge kvAt path stepAt Step Split NodeD SlotD)
open ProverAsm.Model.Layout (Coord coordOf coordTerm)
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

/-- The tuple `i`'s forms. -/
abbrev tup (fss : List (List FormRs)) (i : Nat) : List FormRs := fss.getD i []

/-- The form `j` of the tuple `i`. -/
abbrev formOf (fss : List (List FormRs)) (i j : Nat) : FormRs := (tup fss i).getD j {}

/-- The tuple `i`'s memory. -/
def shpOf (rows : List FormsShape) (i : Nat) : FormsShape := rows.getD i ⟨⟨0, 0⟩, []⟩

/-- The empty tuple buffer: capacity `0`, the dangling pointer `8`. -/
def noBuf : Buf := ⟨0, 8⟩

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (fss : List (List FormRs)) (rows : List FormsShape)
  (m0 : MachineData)

/-! ## The result so far -/

/-- **Before tuple `i`**: the outer buffer (22, its capacity the count 28), the `i` tuples done, no tuple
buffer. -/
def Outer (i : Nat) (r : Res) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  i < fss.length ∧ g 22 = r.ob.ptr ∧ g 23 = BitVec.ofNat 64 i ∧ g 28 = BitVec.ofNat 64 fss.length ∧
    r.ob.cap = fss.length ∧ r.tb = noBuf ∧ r.sh = [] ∧ Mem rt σ0 m0 r.blocks d ∧
    ResAt (coordsRs fss) d.dmem r i 0

/-- **Inside tuple `i`, before its coordinate `j`**: as `Outer`; the tuple's length (24), forms (25) and
buffer (26), its capacity the length; the first `j` coordinates done. -/
def TupG (i j : Nat) (r : Res) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  i < fss.length ∧ j ≤ (tup fss i).length ∧ g 22 = r.ob.ptr ∧ g 23 = BitVec.ofNat 64 i ∧
    g 28 = BitVec.ofNat 64 fss.length ∧ r.ob.cap = fss.length ∧
    g 24 = BitVec.ofNat 64 (tup fss i).length ∧ g 25 = (shpOf rows i).buf.ptr ∧ g 26 = r.tb.ptr ∧
    g 27 = BitVec.ofNat 64 j ∧ r.tb.cap = (tup fss i).length ∧ r.tb.ptr ≠ 0 ∧ r.tb.ptr.toNat % 8 = 0 ∧
    r.sh.length = j ∧ ResAt (coordsRs fss) d.dmem r i j

/-- `TupG`, the heap with the result's blocks and `extra`. -/
def Tup (i j : Nat) (r : Res) (extra : List Blk) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  TupG fss rows i j r g d ∧ Mem rt σ0 m0 (r.blocks ++ extra) d

/-- **The form `j` of tuple `i` is the tree `n` at height `h`**, in memory at the entry, its entries the
form's terms. -/
def Tree (i j : Nat) (n : Node) (h : Nat) : Prop :=
  (shpOf rows i).forms.getD j none = some n ∧ NodeAt m0.dmem h none n ∧ n.entries = (formOf fss i j).terms

/-- **The `Vec` of the coordinates `cs` so far** in the buffer `vb`, on the frame (57, 58, 59): at least
four slots, at most two more than twice the coordinates and four, the coordinates atoms. -/
def VecSt (vb : Buf) (cs : List Coord) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 57 = BitVec.ofNat 64 vb.cap ∧ g 58 = BitVec.ofNat 64 cs.length ∧ g 59 = vb.ptr ∧ cs ≠ [] ∧
    cs.length ≤ vb.cap ∧ 4 ≤ vb.cap ∧ vb.cap ≤ 2 * cs.length + 4 ∧ vb.ptr ≠ 0 ∧ vb.ptr.toNat % 8 = 0 ∧
    CoordsInL d.dmem vb.ptr cs (cs.map fun _ => .atom)

/-- **A form's iteration after `k` terms**, `e` entries left (35): the form `j` of tuple `i` the tree `n`, the
blocks `extra` besides the result's. -/
def ItG (i j : Nat) (n : Node) (h k : Nat) (r : Res) (e : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  TupG fss rows i j r g d ∧ j < (tup fss i).length ∧ Tree fss rows m0 i j n h ∧ k ≤ count n ∧
    g 35 = BitVec.ofNat 64 e

/-- `ItG`, the heap with the result's blocks and `extra`. -/
def It (i j : Nat) (n : Node) (h k : Nat) (r : Res) (extra : List Blk) (e : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ItG fss rows m0 i j n h k r e g d ∧ Mem rt σ0 m0 (r.blocks ++ extra) d

/-- **The first phase**: no term with a nonzero coefficient among the first `k`. -/
def It1 (i j : Nat) (n : Node) (h k : Nat) (r : Res) (e : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  It rt σ0 fss rows m0 i j n h k r [] e g d ∧ csTo n.entries k = []

/-- **The second phase**: the coordinates so far in the `Vec`'s buffer `vb`. -/
def It2 (i j : Nat) (n : Node) (h k : Nat) (r : Res) (vb : Buf) (e : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  It rt σ0 fss rows m0 i j n h k r (vb.block 32) e g d ∧ VecSt vb (csTo n.entries k) g d

/-- An iteration in phase `ph` (`false` the first, `true` the second). -/
def ItP (ph : Bool) (i j : Nat) (n : Node) (h k : Nat) (r : Res) (e : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  if ph then ∃ vb, It2 rt σ0 fss rows m0 i j n h k r vb e g d else It1 rt σ0 fss rows m0 i j n h k r e g d

/-! ## The entry and the outer loop -/

/-- `mo`: after the outer buffer's `malloc(24 n)`, `n ≥ 1` (21 its size): RAX (22) null, or the block. -/
def PMo (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ 0 < fss.length ∧ g 21 = BitVec.ofNat 64 (24 * fss.length) ∧
    ((g 22 = 0 ∧ Mem rt σ0 m0 [] d) ∨ (g 22 ≠ 0 ∧ (g 22).toNat % 8 = 0 ∧
      Mem rt σ0 m0 [(g 22, 24 * fss.length)] d))

/-- `oh`: before tuple `i`, its header (30) and the outer buffer's slot (31). -/
def POh (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i r, Outer rt σ0 fss m0 i r g d ∧ g 30 = off (reg m0 .rsi) (24 * i) ∧ g 31 = off r.ob.ptr (24 * i)

/-- `mt`: after the tuple's `malloc(32 L)`, `L ≥ 1`: RAX (26) null, or the block. -/
def PMt (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i r, i < fss.length ∧ g 22 = r.ob.ptr ∧ g 23 = BitVec.ofNat 64 i ∧ g 28 = BitVec.ofNat 64 fss.length ∧
    r.ob.cap = fss.length ∧ r.tb = noBuf ∧ r.sh = [] ∧ ResAt (coordsRs fss) d.dmem r i 0 ∧
    0 < (tup fss i).length ∧ g 24 = BitVec.ofNat 64 (tup fss i).length ∧ g 25 = (shpOf rows i).buf.ptr ∧
    g 30 = off (reg m0 .rsi) (24 * i) ∧ g 31 = off r.ob.ptr (24 * i) ∧ d.df = false ∧
    ((g 26 = 0 ∧ Mem rt σ0 m0 r.blocks d) ∨ (g 26 ≠ 0 ∧ (g 26).toNat % 8 = 0 ∧
      Mem rt σ0 m0 (r.blocks ++ [(g 26, 32 * (tup fss i).length)]) d))

/-- `fh`: before form `j`, its header (32). -/
def PFh (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j r, Tup rt σ0 fss rows m0 i j r [] g d ∧ j < (tup fss i).length ∧
    g 32 = off (shpOf rows i).buf.ptr (24 * j)

/-! ## A form's terms -/

/-- `p1L`: the lazy root: the form's root (33), height (34), entries (35), the flag (36). -/
def PP1L (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j r, Tup rt σ0 fss rows m0 i j r [] g d ∧ j < (tup fss i).length ∧
    (((shpOf rows i).forms.getD j none = none ∧ g 35 = 0 ∧ (formOf fss i j).terms = []) ∨
      ∃ n h, Tree fss rows m0 i j n h ∧ g 33 = n.addr ∧ g 34 = BitVec.ofNat 64 h ∧
        g 35 = BitVec.ofNat 64 (count n) ∧ (g 36).getLsbD 0 = true)

/-- The front at the leaf edge after `k ≥ 1` terms: the leaf (37) and the index (38). -/
def FrontE (n : Node) (k : Nat) (g : Nat → BitVec 64) : Prop :=
  1 ≤ k ∧ frontEdge n k = (g 37, (g 38).toNat) ∧ (g 38).toNat ≤ 11

/-- `p1N`, `p2`: the head at the front's leaf edge, the flag set. -/
def PHead (ph : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h k r, ItP rt σ0 fss rows m0 ph i j n h k r (count n - k) g d ∧ FrontE n k g ∧ (g 36).getLsbD 0 = true

/-- The lazy root's descent's base: the first phase at `k = 0`, an entry left. -/
def LazyB (i j : Nat) (n : Node) (h : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ r, It1 rt σ0 fss rows m0 i j n h 0 r (count n) g d ∧ 0 < count n ∧ g 34 = BitVec.ofNat 64 h

/-- `ld`: a step at a time, the node (37) at height `h - done` (39), the height's low three bits (40). -/
def PLd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h, LazyB rt σ0 fss rows m0 i j n h g d ∧ (g 39).toNat < (g 40).toNat ∧
    (g 40).toNat = h % 8 ∧ NodeD m0.dmem (DyingNext.nodeBlocks n) [] (frontEdge n 0) (h - (g 39).toNat) (g 37)

/-- `lx j`: by 8, the node (37) at height `left - j` (41). -/
def PLx (jx : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h, LazyB rt σ0 fss rows m0 i j n h g d ∧ 8 ∣ (g 41).toNat ∧ 8 ≤ (g 41).toNat ∧
    NodeD m0.dmem (DyingNext.nodeBlocks n) [] (frontEdge n 0) ((g 41).toNat - jx) (g 37)

/-- `lf`: the first leaf (37). -/
def PLf (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h, LazyB rt σ0 fss rows m0 i j n h g d ∧ frontEdge n 0 = (g 37, 0)

/-- The climb's base: an entry left after `k`, the path's split. -/
def ClimbB (ph : Bool) (i j : Nat) (n : Node) (h k : Nat) (pre : List Step) (s : Step) (post : List Step)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ r, ItP rt σ0 fss rows m0 ph i j n h k r (count n - k) g d ∧ k < count n ∧ Split m0.dmem n h k pre s post

/-- `c1`, `c2`: the climb at the path's node `x` (37), its height (39); in the second phase R8's low byte
`x + 1` (60). -/
def PCl (ph : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h k pre s post x, ClimbB rt σ0 fss rows m0 ph i j n h k pre s post g d ∧ x < pre.length ∧
    g 37 = (stepAt n k x).addr ∧ g 39 = BitVec.ofNat 64 x ∧ (ph → (g 60).toNat % 256 = (x + 1) % 256)

/-- `c1m`, `c2m`: at the parent (37) of the path's node `x`, the edge's index (41), the parent's height
`x + 1` (39); in the second phase RDI `x` (61), R9's low byte `x + 1` (62), R8's `x + 2` (60). -/
def PClm (ph : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h k pre s post x, ClimbB rt σ0 fss rows m0 ph i j n h k pre s post g d ∧ x < pre.length ∧
    g 37 = (stepAt n k (x + 1)).addr ∧ g 41 = BitVec.ofNat 64 (stepAt n k (x + 1)).idx ∧
    g 39 = BitVec.ofNat 64 (x + 1) ∧
    (ph → g 61 = BitVec.ofNat 64 x ∧ (g 62).toNat % 256 = (x + 1) % 256 ∧ (g 60).toNat % 256 = (x + 2) % 256)

/-- The descent's base: the entry's node `s` (37), its index (41); the climbs (39). -/
def DescB (ph : Bool) (i j : Nat) (n : Node) (h k : Nat) (pre : List Step) (s : Step) (post : List Step)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ClimbB rt σ0 fss rows m0 ph i j n h k pre s post g d ∧ pre ≠ [] ∧ g 37 = s.addr ∧
    g 41 = BitVec.ofNat 64 s.idx ∧ g 39 = BitVec.ofNat 64 pre.length

/-- `d1`, `d2`: a step at a time, the edge word (42) `left` loads from the leaf edge; in the first phase the
steps done (44) below the low three bits (43); in the second, the steps done (64) below them (63). -/
def PD (ph : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h k pre s post, DescB rt σ0 fss rows m0 ph i j n h k pre s post g d ∧
    let done := (g (if ph then 64 else 44)).toNat
    let lo := (g (if ph then 63 else 43)).toNat
    done < lo ∧ lo = pre.length % 8 ∧ (ph → g 61 = BitVec.ofNat 64 (pre.length - 1)) ∧
    SlotD m0.dmem (DyingNext.nodeBlocks n) [] (frontEdge n (k + 1)) (pre.length - done) (g 42)

/-- `dx jx`, `d2x jx`: by 8, the steps left (43, 39 in the second phase): at `jx = 0` the edge word (42),
else the node (42). -/
def PDx (ph : Bool) (jx : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h k pre s post, ClimbB rt σ0 fss rows m0 ph i j n h k pre s post g d ∧ pre ≠ [] ∧
    g 37 = s.addr ∧ g 41 = BitVec.ofNat 64 s.idx ∧
    let left := (g (if ph then 39 else 43)).toNat
    8 ∣ left ∧ 8 ≤ left ∧
    if jx = 0 then SlotD m0.dmem (DyingNext.nodeBlocks n) [] (frontEdge n (k + 1)) left (g 42)
    else NodeD m0.dmem (DyingNext.nodeBlocks n) [] (frontEdge n (k + 1)) (left - jx) (g 42)

/-- `k1`, `k2`: the entry `k`, in its node (37) at its index (41), the front after it at the leaf (69) and
the index (38). -/
def PK (ph : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h k r, ItP rt σ0 fss rows m0 ph i j n h k r (count n - k) g d ∧ k < count n ∧
    (kvAt n h k).1 = g 37 ∧ (kvAt n h k).2.2 = (g 41).toNat ∧ frontEdge n (k + 1) = (g 69, (g 38).toNat) ∧
    (g 38).toNat ≤ 11

/-- The entry `k`'s term `t`, the iteration after it. -/
def Ent (ph : Bool) (i j : Nat) (n : Node) (h k : Nat) (r : Res) (t : List Nat × E) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ItP rt σ0 fss rows m0 ph i j n h k r (count n - k - 1) g d ∧ k < count n ∧ n.entries[k]? = some t ∧ frontEdge n (k + 1) = (g 37, (g 38).toNat) ∧ (g 38).toNat ≤ 11

/-- `kv1 len`, `kv2 len`: the entry `k`'s term, its coefficient nonzero and in `K`, its monomial of `len ≤ 2`
indices: its node (47), `3 idx` (48), its key (45) and the key's buffer (46), the coefficient's words. -/
def PKv (ph : Bool) (len : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h k r t, Ent rt σ0 fss rows m0 ph i j n h k r t g d ∧ t.2 ≠ 0 ∧ t.1.length = len ∧ len ≤ 2 ∧
    (kvAt n h k).1 = g 47 ∧ (g 48).toNat = 3 * (kvAt n h k).2.2 ∧ (kvAt n h k).2.2 < 11 ∧
    g 45 = off (g 47) (8 + 24 * (kvAt n h k).2.2) ∧
    g 49 = t.2.c0.lane.toBitVec ∧ g 50 = t.2.c1.lane.toBitVec ∧ g 51 = t.2.c2.lane.toBitVec ∧
    t.2.c1 = 0 ∧ t.2.c2 = 0 ∧
    ∃ b, UsizesAt m0.dmem (g 45) b t.1 ∧ (0 < len → g 46 = b.ptr)

/-- The coordinate of a term with a nonzero coefficient, its tag (53) and fields. -/
def CrdG (t : List Nat × E) (g : Nat → BitVec 64) : Prop := CrdW (coordTerm t) (g 53) (g 54) (g 55) (g 56)

/-- `m1`: after `malloc(128)` for the `Vec` of the first coordinate: RAX (52) null, or the block. -/
def PM1 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h k r t, ItG fss rows m0 i j n h k r (count n - k - 1) g d ∧ d.df = false ∧ k < count n ∧
    n.entries[k]? = some t ∧ t.2 ≠ 0 ∧ csTo n.entries k = [] ∧
    frontEdge n (k + 1) = (g 37, (g 38).toNat) ∧ (g 38).toNat ≤ 11 ∧ CrdG t g ∧
    ((g 52 = 0 ∧ Mem rt σ0 m0 r.blocks d) ∨
      (g 52 ≠ 0 ∧ (g 52).toNat % 8 = 0 ∧ Mem rt σ0 m0 (r.blocks ++ [(g 52, 128)]) d))

/-- `mb`: the `Vec`'s buffer (52). -/
def PMb (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h k r t, It rt σ0 fss rows m0 i j n h k r [(g 52, 128)] (count n - k - 1) g d ∧ k < count n ∧
    n.entries[k]? = some t ∧ t.2 ≠ 0 ∧ csTo n.entries k = [] ∧
    frontEdge n (k + 1) = (g 37, (g 38).toNat) ∧ (g 38).toNat ≤ 11 ∧ CrdG t g ∧ g 52 ≠ 0 ∧
    (g 52).toNat % 8 = 0

/-- The push's base: the `Vec` of the coordinates of the first `k` terms, the term `k`'s coordinate to push. -/
def PushB (i j : Nat) (n : Node) (h k : Nat) (r : Res) (vb : Buf) (t : List Nat × E) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  It rt σ0 fss rows m0 i j n h k r (vb.block 32) (count n - k - 1) g d ∧ VecSt vb (csTo n.entries k) g d ∧
    k < count n ∧ n.entries[k]? = some t ∧ t.2 ≠ 0 ∧
    frontEdge n (k + 1) = (g 37, (g 38).toNat) ∧ (g 38).toNat ≤ 11 ∧ CrdG t g

/-- `rc`: the `Vec` full, its new capacity twice the old (66). -/
def PRc (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h k r vb t, PushB rt σ0 fss rows m0 i j n h k r vb t g d ∧ (csTo n.entries k).length = vb.cap ∧
    g 66 = BitVec.ofNat 64 (2 * vb.cap)

/-- `ra`: after `realloc` to the new capacity (66): RAX (65) null, the `Vec` as it was; or the new buffer,
holding the old one's coordinates. -/
def PRa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h k r vb t, ItG fss rows m0 i j n h k r (count n - k - 1) g d ∧ d.df = false ∧ k < count n ∧
    n.entries[k]? = some t ∧ t.2 ≠ 0 ∧
    frontEdge n (k + 1) = (g 37, (g 38).toNat) ∧ (g 38).toNat ≤ 11 ∧ CrdG t g ∧
    VecSt vb (csTo n.entries k) g d ∧ (csTo n.entries k).length = vb.cap ∧
    g 66 = BitVec.ofNat 64 (2 * vb.cap) ∧
    ((g 65 = 0 ∧ Mem rt σ0 m0 (r.blocks ++ vb.block 32) d) ∨
      (g 65 ≠ 0 ∧ (g 65).toNat % 8 = 0 ∧ Mem rt σ0 m0 (r.blocks ++ [(g 65, 32 * (2 * vb.cap))]) d ∧
        CoordsInL d.dmem (g 65) (csTo n.entries k) ((csTo n.entries k).map fun _ => .atom)))

/-- `pu`: the push into the `Vec`'s slot `len` (67), the `Vec` with room. -/
def PPu (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j n h k r vb t, PushB rt σ0 fss rows m0 i j n h k r vb t g d ∧ (csTo n.entries k).length < vb.cap ∧
    g 67 = off vb.ptr (32 * (csTo n.entries k).length)

/-! ## The coordinate's store -/

/-- `dc`: the one coordinate `c` copied out, its `Vec` (the buffer `vb`, length `0`) to drop. -/
def PDc (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ (i j : Nat) (r : Res) (vb : Buf) (c : Coord), Tup rt σ0 fss rows m0 i j r (vb.block 32) g d ∧ j < (tup fss i).length ∧
    ((coordsRs fss).getD i []).getD j default = c ∧ CrdW c (g 53) (g 54) (g 55) (g 56) ∧
    g 57 = BitVec.ofNat 64 vb.cap ∧ g 59 = vb.ptr ∧ 4 ≤ vb.cap ∧ vb.cap < 2 ^ 58 ∧ vb.ptr ≠ 0 ∧
    vb.ptr.toNat % 8 = 0

/-- `dr`: after the drop, the one coordinate `c`. -/
def PDr (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j r c, Tup rt σ0 fss rows m0 i j r [] g d ∧ j < (tup fss i).length ∧
    ((coordsRs fss).getD i []).getD j default = c ∧ CrdW c (g 53) (g 54) (g 55) (g 56)

/-- **The coordinate's words** (53 to 56) and its shape `s`: an atom's tag and fields, or a `Sum`'s tag `6`
and `Vec` (capacity, buffer, length) holding its terms, atoms. -/
def CrdS (c : Coord) (s : CShape) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (s = .atom ∧ CrdW c (g 53) (g 54) (g 55) (g 56)) ∨
    ∃ cs vb, c = .sum cs ∧ s = .sum vb (cs.map fun _ => .atom) ∧ g 53 = 6 ∧
      g 54 = BitVec.ofNat 64 vb.cap ∧ g 55 = vb.ptr ∧ g 56 = BitVec.ofNat 64 cs.length ∧
      cs.length ≤ vb.cap ∧ vb.cap < 2 ^ 58 ∧ vb.ptr ≠ 0 ∧ vb.ptr.toNat % 8 = 0 ∧
      CoordsInL d.dmem vb.ptr cs (cs.map fun _ => .atom)

/-- `st`: the coordinate `j` of tuple `i` and its shape, its blocks allocated; the tuple's slot `j` (68) and
the outer buffer's slot `i` (31). -/
def PSt (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i j r s, Tup rt σ0 fss rows m0 i j r s.blocks g d ∧ j < (tup fss i).length ∧
    CrdS (((coordsRs fss).getD i []).getD j default) s g d ∧
    g 68 = off r.tb.ptr (32 * j) ∧ g 31 = off r.ob.ptr (24 * i)

end

end

end ProverAsm.Bus.X64.LayoutOf.CoordFromIter
