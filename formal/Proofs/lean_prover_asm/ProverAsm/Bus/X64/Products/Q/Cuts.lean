module

public import ProverAsm.Bus.X64.Products.BIN.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `Q`, the quaternary layer's setup

`Q` runs from the quaternary branch of the layers' loop (`.LBB384_242`, directive 2039, the layer
even) to the round loop's head (`RL`, directive 5159), over directives 2039 to 2688, 2773 to 2810
and 3098 to 5158 (the rest of 2689 to 3191 is `CH`'s, the children):

- the three `QuaternaryLayerState::new` (`gkr.rs:886`): each takes `layers[t][layer - 2]` and pads
  its values with ones to a multiple of four;
- the three `coarsen(ones, layer)` (`gkr.rs:889`), inlined, and `Vec::with_capacity(round_count)`;
- `SplitEq::new` and its `eq_table`s (`gkr.rs:899`), and the first message of each tree
  (`round_message`), through `vertical::message`'s or `round_message_scalar`'s dispatch.

Ghosts 200 to 279. R13 holds `2^59` throughout. At `qs`: 200 the point's length (RBX), 201 the layer
(R14). From `h0` on: 202
the current tree's layers' pointer (`2632`, `2656`, `2680(%rsp)`), 204, 205 the point's capacity and
pointer, 206 `3 (layer - 2)` (R15, the index of `layers[t][layer - 2]`'s header in words), 207 the
header's address; in a tree's padding 208 its values' length, 209, 210 their
capacity and pointer, 211 the slots the fill writes (region `o0`, born), 212, 213 the fill loops'
counters, 214 the last slot's index, 216 the padded length; 218 to 226 the three trees' values' capacity, pointer and length.
691 to 694 the results of the scalar message's two divisions (`afterDiv`, the windows' count and
rows); 900 on the values a `snap` cut at a call holds that its walk's cut cannot state (`snapσ`).

The local area's words (offsets of `(%rsp)`): the point's `Vec` at 488, the layer at 128,
`layer - 2` at 2584, `round_count` at 2288; the vector being padded at 1472 (and at 1216 after);
the trees' `QuaternaryLayerState`s at 672, 776 and 880 (104 bytes each: values, groups, spare,
ones, logical rows), copied to 1808 by `memcpy`.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

namespace Q

/-- The first of a cut's own regions after the `ProverState` (`R.psR`, `own 0`). -/
def o0 : Nat := own 1

/-- The directive each cut's calls return to, for the cuts whose walks call (a walk whose calls
return to two places stops at each call's directive instead, at a `snap` cut). -/
def retT : List (Nat × Nat) :=
  [(2053, 8612), (2149, 8625), (2241, 8639), (2310, 2332), (2344, 2358), (2449, 2463), (2559, 2573),
    (2648, 2674), (2773, 2792), (3110, 3155), (3242, 3267), (3283, 4890), (3321, 3327), (3438, 3444),
    (3574, 3578), (3679, 3776), (3890, 3893), (3993, 4091), (4094, 4830), (4622, 4830), (4840, 4859),
    (4869, 4887), (4897, 3410), (3512, 4901), (3651, 3776), (3827, 4904), (3965, 4091), (4913, 4920), (4932, 4938), (5041, 4994), (5061, 5021), (5145, 5151), (3192, 5145),
    (5151, 5157), (3540, 4913), (3856, 4932)]

/-- A cut of `Q` (`BIN.cutB`): R13 the constant `2^59` throughout (`RL`'s head needs it), the
layers' loop's words (`BIN.wLoop`: `ps`, `D` (ghost 26), the result, the layers' `Vec`s at 2624, ghosts
120 to 128) and the `ProverState` (`R.psR`), then the cut's own regions from `o0`; its calls return to
`retT`'s directive. -/
def qcut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (task : Sym := .lit 0) : Cut2 :=
  BIN.cutB i regs (BIN.wLoop ++ words) (R.psR ++ rs) (R.psA ++ al) ro born ((retT.lookup i).getD 0) [] task

/-- The value of the write at `(r, off)` of `n` bytes, the first of `ws` there (as `findWrite`). -/
def writeAt (r off n : Nat) (ws : List Write) : Option Sym :=
  (ws.find? fun w => w.r == r && decide (w.off ≤ off) && decide (off < w.off + w.n)).bind fun w =>
    if w.off == off && w.n == n then some w.v else none

/-- `e` with each of its subterms that `tbl` names its ghost. -/
def abst (tbl : List (Sym × Nat)) : Sym → Sym
  | .bin op w a b => ((tbl.find? (·.1 == .bin op w a b)).map fun q => .var q.2).getD
      (.bin op w (abst tbl a) (abst tbl b))
  | .un op w a => ((tbl.find? (·.1 == .un op w a)).map fun q => .var q.2).getD (.un op w (abst tbl a))
  | e => ((tbl.find? (·.1 == e)).map fun q => .var q.2).getD e

/-- The ghosts of `snap A S i g` (from `g` on) and the leaf's values they stand for: of the values of
the registers and words that `A`'s ghosts and regions cannot state, those that the others do not state
either (a value built of another, a ghost, is not one). -/
def snapσ (A : Cut2) (S : SState) (g : Nat := 900) : List (Nat × Sym) := Id.run do
  let ok : Sym → Bool := fun e => (tsub [] [] A.toCut A.toCut e).isSome
  let regs := allRegs.filterMap fun r => if r == .rsp then none else S.reg r
  let words := ((A.words ++ S.mem).map fun w => (w.r, w.off, w.n)).eraseDups.filterMap fun q =>
    writeAt q.1 q.2.1 q.2.2 (S.mem ++ S.known)
  let mut vs : List Sym := []
  for v in regs ++ words do
    if !ok v && !vs.contains v then vs := vs ++ [v]
  for v in vs do
    let rest := vs.filter (· != v)
    if ok (abst (rest.map (·, 0)) v) then vs := rest
  return vs.zipIdx.map fun (v, j) => (g + j, v)

/-- **A cut at a call** (directive `i`, returning to `i + 1`), on a walk from `A` whose leaf there is
`S`: `A`'s regions and facts, the registers and words of `S`, with the values `A`'s ghosts and regions
cannot state ghosts from `g` on (`snapσ`, an edge from `A` sets them), and the vector registers `A`
states. -/
def snap (A : Cut2) (S : SState) (i : Nat) (g : Nat := 900) : Cut2 :=
  let tbl := (snapσ A S g).map fun q => (q.2, q.1)
  { A with
    i := i
    ret := i + 1
    regs := allRegs.filterMap fun r => if r == .rsp then
        (S.reg r).bind fun v => if regOk [] [] A.toCut A.toCut S (r, v) then some (r, v) else none
      else (S.reg r).map fun v => (r, abst tbl v)
    vregs := S.vregs.filter (vregOk [] [] A.toCut A.toCut S)
    words := ((A.words ++ S.mem).map fun w => (w.r, w.off, w.n)).eraseDups.filterMap fun q =>
      (writeAt q.1 q.2.1 q.2.2 (S.mem ++ S.known)).map fun v => ⟨q.1, q.2.1, q.2.2, abst tbl v⟩ }

/-- `e` is at most `n` deep and built of literals, ghosts below 700 (not a `gcut`'s), pointers, labels and
operations: a term a cut can state. -/
def small : Nat → Sym → Bool
  | 0, _ => false
  | _ + 1, .var j => decide (j < 700)
  | _ + 1, .lit _ | _ + 1, .ptr _ _ | _ + 1, .label _ => true
  | n + 1, .bin _ _ a b => small n a && small n b
  | n + 1, .un _ _ a => small n a
  | _, _ => false

/-- The terms `xs` of a leaf as a cut states them: the small ones kept, the others ghosts from `g`. -/
def ghosts (g : Nat) : List Sym → List Sym
  | [] => []
  | x :: xs => if small 6 x then x :: ghosts g xs else .var g :: ghosts (g + 1) xs

/-- How many of `xs` `ghosts` makes ghosts. -/
def nGhosts (xs : List Sym) : Nat := (xs.filter fun x ↦ !small 6 x).length

/-- **A cut in the middle of arithmetic** (directive `i`), on a walk from `A` whose leaf there is
`S`: `A`'s regions and facts, the registers, the vector registers' lanes and the words `S` holds
(those of `A`'s positions and those `S` wrote, eight bytes or fewer), each large or unstatable term
a ghost from `g` on (registers, then lanes, then words); a `gcut`'s ghosts (700 on) never kept, so
that two `gcut`s in a row alternate between 700 and 800 on. -/
def gcut (A : Cut2) (S : SState) (i g : Nat) : Cut2 :=
  let rs := allRegs.filterMap fun r ↦ (S.reg r).map (r, ·)
  let rv := ghosts g (rs.map (·.2))
  let g1 := g + nGhosts (rs.map (·.2))
  let ls := S.vregs.flatMap (·.2)
  let lv := ghosts g1 ls
  let g2 := g1 + nGhosts ls
  let pos := ((A.words ++ S.mem).filter (fun w ↦ decide (w.n ≤ 8) && decide (w.r < A.rs.length))).map
    (fun w ↦ (w.r, w.off, w.n)) |>.eraseDups
  let ws := pos.filterMap fun q ↦ match findWrite q.1 q.2.1 (S.mem ++ S.known) with
    | some (v, 0) => some (q, v)
    | _ => none
  let wv := ghosts g2 (ws.map (·.2))
  let (vr, _) := S.vregs.foldl (fun (acc : List (RegMm × List Sym) × List Sym) p ↦
    (acc.1 ++ [(p.1, acc.2.take p.2.length)], acc.2.drop p.2.length)) ([], lv)
  { A with
    i := i
    ret := 0
    regs := (rs.map (·.1)).zip rv
    vregs := vr
    words := (ws.map (·.1)).zip wv |>.map fun (q, v) ↦ ⟨q.1, q.2.1, q.2.2, v⟩ }

/-- Leaf `j`'s state of a walk's leaves (a compiled check reads it from the walk). -/
def leafAt (lv : Option (List Leaf)) (j : Nat) : SState :=
  match (lv.getD [])[j]? with
  | some lf => lf.S
  | none => init [] [] [] [] []

/-- The calls' directives in `Q`'s range: the walks whose calls return to two places stop there. -/
def calls : List Nat :=
  [2331, 2357, 2401, 2406, 2462, 2510, 2515, 2572, 2621, 2626, 2673, 2791, 2806, 3154, 3266, 3282, 3326,
    3409, 3443, 3577, 3650, 3775, 3892, 3964, 4090, 4829, 4858, 4886, 4889, 4893, 4896, 4900, 4903, 4907,
    4912, 4919, 4927, 4931, 4937, 4946, 4952, 4960, 4966, 4980, 4993, 5007, 5020, 5030, 5040, 5050, 5060,
    5144, 5150, 5156]

end Q

/-- **The quaternary layer's start** (`.LBB384_242`, directive 2039), `Q`'s entry: RBX the point's
length (200), R14 the layer (201). -/
def qs : Cut2 := Q.qcut 2039 [(.rbx, .var 200), (.r14, .var 201)] []

/-- The panics `Q` reaches: the layers' index out of bounds (`.LBB384_1121` to `_1123`), an
allocation's failure (`_1040`, `_1053`, `_1119`, `_1131`, `_1132`), the point's slice (`_1085`). -/
def qPanics : List Nat :=
  [9125, 9128, 9131, 8686, 8724, 9114, 9179, 8918, 9185, 8751, 8753, 8758, 8760, 8953, 8959, 8966,
    8973, 8975, 8981, 8994, 9005, 9013, 9020, 9030, 9108, 9171, 9195, 9199]

namespace Q

/-- `layer - 2`. -/
def lm2 : Sym := .bin .add .W64 (.var 201) (.lit 18446744073709551614)

/-- `round_count = D - layer`. -/
def rc : Sym := .bin .sub .W64 (.var 26) (.var 201)

/-- The width, `1 << round_count`. -/
def width : Sym := .bin .shl .W64 (.lit 1) rc

/-- The words from `h0` on: the point's `Vec`, the layer, `layer - 2`. -/
def wQ : List Write :=
  [⟨8, 488, 8, .var 204⟩, ⟨8, 496, 8, .var 205⟩, ⟨8, 504, 8, .var 200⟩, ⟨8, 128, 8, .var 201⟩,
    ⟨8, 2584, 8, lm2⟩]

/-- Tree `t`'s `QuaternaryLayerState` (at `672 + 104 t`): its values (ghosts `218 + 3 t` to `220 + 3 t`,
the capacity, pointer and length), empty `groups` and `spare` (dangling `64`), empty `ones`
(dangling `8`), the width. -/
def wT (t : Nat) (b : Nat := 672) : List Write :=
  let o := b + 104 * t
  [⟨8, o, 8, .var (218 + 3 * t)⟩, ⟨8, o + 8, 8, .var (219 + 3 * t)⟩, ⟨8, o + 16, 8, .var (220 + 3 * t)⟩,
    ⟨8, o + 24, 8, .lit 0⟩, ⟨8, o + 32, 8, .lit 64⟩, ⟨8, o + 40, 8, .lit 0⟩, ⟨8, o + 48, 8, .lit 0⟩,
    ⟨8, o + 56, 8, .lit 64⟩, ⟨8, o + 64, 8, .lit 0⟩, ⟨8, o + 72, 8, .lit 0⟩, ⟨8, o + 80, 8, .lit 8⟩,
    ⟨8, o + 88, 8, .lit 0⟩, ⟨8, o + 96, 8, width⟩]

/-- The words before tree `t`'s state: `round_count` and the trees before it. -/
def wBefore (t : Nat) : List Write :=
  (if t = 0 then [] else [⟨8, 2288, 8, rc⟩]) ++ (List.range t).flatMap wT

/-- The header of `layers[t][layer - 2]`: at the layers' pointer (202) plus `8 · 3 (layer - 2)`. -/
def hdrAl (r : Nat) : Sym × Nat × Int :=
  (.bin .add .W64 (.var 202) (.bin .mul .W64 (.var 206) (.lit 8)), r, 0)

/-- The values' length rounded up to a multiple of four, at least four (ghost 215: a cut's value has
no `ite`, which an edge's check cannot rewrite). -/
def rnd : Sym := .var 215

/-- The values' length. -/
def len : Sym := .var 208

/-- The vector being padded, at 1472: its capacity, pointer, length. -/
def wV : List Write := [⟨8, 1472, 8, .var 209⟩, ⟨8, 1480, 8, .var 210⟩, ⟨8, 1488, 8, len⟩]

/-- One `QuaternaryLayerState::new` (`t` the tree): the header's cut (`h`, after the bounds check,
RAX the layers' pointer), the cut after `do_reserve_and_handle` (`rv`), the fill's start (`f`), its
four-slot body (`l4`), its one-slot body (`l1`), its last slot (`l0`), the join (`j`); `rR` and `rX`
the registers of the padded length and of the slots to add; `keep` the other live registers. -/
structure New where
  t : Nat
  h : Nat
  rv : Nat
  f : Nat
  l4 : Nat
  l1 : Nat
  l0 : Nat
  j : Nat
  rR : Reg64
  rX : Reg64
  keep : List (Reg64 × Sym)

/-- The registers through the padding. -/
def New.pad (n : New) : List (Reg64 × Sym) :=
  [(n.rR, rnd), (n.rX, .bin .sub .W64 (rnd) len)] ++ n.keep

/-- The header: region `o0`. -/
def New.hC (n : New) : Cut2 :=
  qcut n.h ((.rax, .var 202) :: (.r15, .var 206) :: n.keep.filter (·.1 != .r15)) (wQ ++ wBefore n.t) (rs := [(207, 24)]) (al := [hdrAl o0])

/-- After `do_reserve_and_handle` (`224(%rsp)` the tree, `160(%rsp)` the width from the second tree on). -/
def New.rvC (n : New) : Cut2 :=
  qcut n.rv ((.r12, len) :: n.pad.filter (·.1 != .rdi))
    (wQ ++ wBefore n.t ++ wV ++ if n.t = 0 then [] else [⟨8, 160, 8, width⟩])

/-- The fill's start: RAX the length. -/
def New.fC (n : New) : Cut2 :=
  qcut n.f ((.rax, len) :: (.r12, len) :: n.pad) (wQ ++ wBefore n.t ++ wV)

/-- The four-slot body: RCX the slots (region `o0`, 96 bytes, born), R12 and RDX the counters. -/
def New.l4C (n : New) : Cut2 :=
  qcut n.l4 ((.rax, len) :: (.rcx, .ptr o0 0) :: (.rdx, .var 213) :: (.r12, .var 212) :: n.pad)
    (wQ ++ wBefore n.t ++ wV) (rs := [(211, 96)]) (born := [o0])

/-- The one-slot body: RCX the slot (region `o0`, 24 bytes, born), RDX the counter. -/
def New.l1C (n : New) : Cut2 :=
  qcut n.l1 ((.rax, len) :: (.rcx, .ptr o0 0) :: (.rdx, .var 213) :: n.pad) (wQ ++ wBefore n.t ++ wV)
    (rs := [(211, 24)]) (born := [o0])

/-- The last slot: RCX it (region `o0`, 24 bytes, born), RAX its index (214). -/
def New.l0C (n : New) : Cut2 :=
  qcut n.l0 ((.rax, .var 214) :: (.rcx, .ptr o0 0) :: n.keep) (wQ ++ wBefore n.t ++ wV)
    (rs := [(211, 24)]) (born := [o0])

/-- The join: `rR` the padded length (216). -/
def New.jC (n : New) : Cut2 :=
  qcut n.j ((n.rR, .var 216) :: n.keep) (wQ ++ wBefore n.t ++ wV)

/-- The first tree's. -/
def n0 : New := ⟨0, 2053, 8612, 2074, 2089, 2105, 2115, 2121, .rbx, .r14, [(.r15, .var 206)]⟩

/-- The second's: RDI the width. -/
def n1 : New := ⟨1, 2149, 8625, 2170, 2186, 2202, 2212, 2218, .rbx, .r14, [(.r15, .var 206), (.rdi, width)]⟩

/-- The third's: R15 the padded length, RBX the slots to add, R14 the layer. -/
def n2 : New := ⟨2, 2241, 8639, 2262, 2278, 2294, 2304, 2310, .r15, .rbx, [(.r14, .var 201), (.rdi, width)]⟩

/-- The trees' states copied to 1808 by `memcpy`. -/
def wTs : List Write := (List.range 3).flatMap fun t ↦ wT t ++ wT t 1808

/-! ### The three `coarsen(ones, layer)` -/

/-- The shift, `layer & 62` (`160(%rsp)`). -/
def shift : Sym := .bin .and .W32 (.un .trunc .W32 (.var 201)) (.lit 62)

/-- The mask of the bits below the shift, complemented (`224(%rsp)`). -/
def mask : Sym := .bin .shl .W64 (.lit 18446744073709551615) shift

/-- The words through the coarsenings, `k` of them done: the shift and mask, `round_count`, the
trees' states and their copies at 1808, the copies' `ones` of the first `k` trees the coarsened
runs (ghosts `680 + 3 t` to `682 + 3 t`, capacity, pointer, length). -/
def wC (k : Nat) : List Write :=
  wQ ++ [⟨8, 2288, 8, rc⟩, ⟨8, 160, 8, shift⟩, ⟨8, 224, 8, mask⟩] ++ (List.range 3).flatMap fun t ↦
    wT t ++ (wT t 1808).map fun w ↦
      if t < k ∧ 1808 + 104 * t + 72 ≤ w.off ∧ w.off < 1808 + 104 * t + 96 then
        { w with v := .var (680 + 3 * t + (w.off - (1808 + 104 * t + 72)) / 8) }
      else w

/-- One inlined `coarsen` (`k` the tree): the first loop's head (`a1`, RAX the bytes left (233),
RCX the run (234)) and body (`b1`, the run region `o0`, read-only); after `malloc` (`pm`, RAX the
block (235)); the block (`bk`, region `o0`, born, 64 bytes); the second loop's head (`a2`, `cur` the
run (238), RAX, R8 and `lenR` the `Vec`'s pointer, capacity and length (239, 240, 241)) and body
(`b2`); after the reallocation (`ra`, `rb`, RAX the new pointer (243), `capR` the new capacity
(244)); the store (`st`, the slot region `o0`, born, at the pointer plus `16 ·` the length); the join
(`jn`). `lo`, `hi` (R12) the coarsened run (236, 237), `nxt` the next run (238); `shR`, `mkR` the
shift's and mask's registers in the second loop; `keep` the second loop's other registers. -/
structure Co where
  k : Nat
  a1 : Nat
  pm : Nat
  a2 : Nat
  b2 : Nat
  ra : Nat
  rb : Nat
  st : Nat
  jn : Nat
  lo1 : Reg64
  nxt1 : Reg64
  cur : Reg64
  nxt : Reg64
  lenR : Reg64
  capR : Reg64
  shR : Reg64
  mkR : Reg64
  keep : List (Reg64 × Sym)

/-- The `Vec` being built. -/
def Co.vec (c : Co) : List (Reg64 × Sym) := [(.rax, .var 239), (.r8, .var 240), (c.lenR, .var 241)]

def Co.a1C (c : Co) : Cut2 :=
  qcut c.a1 [(.rax, .var 233), (.rcx, .var 234), (.rsi, shift), (.rdi, mask)] (wC c.k)

def Co.b1C (c : Co) : Cut2 :=
  qcut (c.a1 + 3) [(.rax, .var 233), (.rcx, .ptr o0 0), (.rsi, shift), (.rdi, mask)] (wC c.k)
    (rs := [(234, 16)]) (ro := [o0])

def Co.pmC (c : Co) : Cut2 :=
  qcut c.pm [(.rax, .var 235), (c.lo1, .var 236), (.r12, .var 237), (c.nxt1, .var 238)] (wC c.k)

def Co.bkC (c : Co) : Cut2 :=
  qcut (c.pm + 2) [(.rax, .ptr o0 0), (c.lo1, .var 236), (.r12, .var 237), (c.nxt1, .var 238)]
    (wC c.k) (rs := [(235, 64)]) (born := [o0])

def Co.a2C (c : Co) : Cut2 :=
  qcut c.a2 (c.vec ++ [(c.cur, .var 238), (c.shR, shift), (c.mkR, mask)] ++ c.keep) (wC c.k)

def Co.b2C (c : Co) : Cut2 :=
  qcut c.b2 (c.vec ++ [(c.cur, .ptr o0 0), (c.shR, shift), (c.mkR, mask)] ++ c.keep) (wC c.k)
    (rs := [(238, 16)]) (ro := [o0])

/-- The words the growth keeps: the old pointer, capacity and length, the new size. -/
def wG : List Write :=
  [⟨8, 48, 8, .var 239⟩, ⟨8, 96, 8, .var 240⟩, ⟨8, 56, 8, .var 241⟩,
    ⟨8, 40, 8, .bin .shl .W64 (.var 244) (.lit 4)⟩]

def Co.grow (c : Co) (i : Nat) : Cut2 :=
  qcut i [(.rax, .var 243), (c.capR, .var 244), (c.nxt, .var 238), (.rbx, .var 236), (.r12, .var 237)]
    (wC c.k ++ wG)

def Co.stC (c : Co) : Cut2 :=
  qcut c.st (c.vec ++ [(c.nxt, .var 238), (.rbx, .var 236), (.r12, .var 237), (c.shR, shift), (c.mkR, mask)] ++
      c.keep) (wC c.k) (rs := [(242, 16)]) (born := [o0])
    (al := [(.bin .add .W64 (.var 239) (.bin .shl .W64 (.var 241) (.lit 4)), o0, 0)])

def Co.jnC (c : Co) : Cut2 :=
  qcut c.jn (c.vec ++ (if c.k = 2 then [] else [(c.shR, shift), (c.mkR, mask)]) ++ c.keep) (wC c.k)

/-- Its cuts. -/
def Co.cuts (c : Co) : List Cut2 :=
  [c.a1C, c.b1C, c.pmC, c.bkC, c.a2C, c.b2C, c.grow c.ra, c.grow c.rb, c.stC, c.jnC]

/-- The first tree's `ones` (`1720(%rsp)`, its end at 2928). -/
def c0 : Co := ⟨0, 2341, 2358, 2366, 2369, 2402, 2407, 2414, 2426, .r14, .r15, .r15, .r14, .r9, .r15,
  .rsi, .rdi, []⟩

/-- The second's (`480(%rsp)`, its end at 2600 (set before `Q`), in RCX through the second loop (245)). -/
def c1 : Co := ⟨1, 2446, 2463, 2473, 2476, 2511, 2516, 2524, 2536, .r15, .r14, .r14, .r15, .r9, .r14,
  .rsi, .rdi, [(.rcx, .var 245)]⟩

/-- The third's (`632(%rsp)`, its end at 2920): the shift in RCX, the mask in RDX, the length in RDI,
RSI `1192(%rsp)` (246). -/
def c2 : Co := ⟨2, 2556, 2573, 2583, 2586, 2622, 2627, 2634, 2648, .r15, .r14, .r14, .r15, .rdi, .r14,
  .rcx, .rdx, [(.rsi, .var 246)]⟩

/-- After `memcpy` copied the trees' states to 1808: R14 the layer. -/
def mc : Cut2 := qcut 2332 [(.r14, .var 201)] (wQ ++ [⟨8, 2288, 8, rc⟩] ++ wTs)

/-- `mc` but the copies (what `memcpy`'s call states; its contract gives the copies). -/
def mc0 : Cut2 := { mc with words := mc.words.filter fun w ↦ !(decide (1808 ≤ w.off) && decide (w.off < 2120)) }

/-- After `malloc` for the round point (`Vec::with_capacity(round_count)`): RAX its block (247), R14
the layer. -/
def rp : Cut2 := qcut 2674 [(.rax, .var 247), (.r14, .var 201)] (wC 3)

/-! ### `SplitEq::new(&point[1..])` -/

/-- The round point's `Vec` (`with_capacity(round_count)`, its block 247, also at 1192). -/
def wR : List Write := [⟨8, 2184, 8, .var 689⟩, ⟨8, 2192, 8, .var 247⟩, ⟨8, 2200, 8, .lit 0⟩, ⟨8, 1192, 8, .var 247⟩]

/-- A cut of a dispatch, or of `SplitEq::new`'s calls (`eq_table` may dispatch): `IN_TASK`'s byte
`task` (shared region 24), the `Pool` (region `o0`, ghost 229, `poolBytes`, its address read from
`POOL`'s word), then the regions `rs` (from `o0 + 1`). -/
def dcut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (task : Sym := .lit 0) : Cut2 :=
  qcut i regs words ((229, 640) :: rs) ((.var 229, o0, 0) :: al) ro born task

/-- `SplitEq::new`'s start (`.LBB384_352`, directive 2773): the layer not the root-most; the `Pool`
for `eq_table`'s call. -/
def se : Cut2 := dcut 2773 [] (wC 3 ++ wR)

/-- The point's length less one, the variables'. -/
def nv : Sym := .bin .add .W64 (.var 200) (.lit 18446744073709551615)

/-- After the first `eq_table` (`lo`, over `point[1..1 + lo_bits]`): `lo_bits` (262), `lo` at 1472
(248 to 250, its capacity, pointer, length). -/
def wE1 : List Write :=
  [⟨8, 272, 8, .var 262⟩, ⟨8, 1472, 8, .var 248⟩, ⟨8, 1480, 8, .var 249⟩, ⟨8, 1488, 8, .var 250⟩]

/-- `lo`'s length over eight, `lo8`'s. -/
def n8 : Sym := .bin .shr .W64 (.var 250) (.lit 3)

/-- `lo`'s pointer and length kept, `lo8`'s length. -/
def wE2 : List Write := [⟨8, 280, 8, .var 249⟩, ⟨8, 288, 8, .var 250⟩, ⟨8, 128, 8, n8⟩]

/-- `ws` but the words in `[lo, hi)` and at `offs`. -/
def drop (ws : List Write) (lo hi : Nat) (offs : List Nat) : List Write :=
  ws.filter fun w ↦ ¬ (lo ≤ w.off ∧ w.off < hi) ∧ w.off ∉ offs

/-- The words of `SplitEq::new` after the first `eq_table`. -/
def wE : List Write := wC 3 ++ wR ++ wE1

/-- From `lo8`'s allocation on: the trees' states at 672 (now scratch), the layer (now `lo8`'s
length) and the shift dropped. -/
def wE' : List Write := drop wE 672 984 [128, 160] ++ wE2

/-- The registers through `SplitEq::new`: RBX the variables' count, R12 the point's pointer. -/
def rE : List (Reg64 × Sym) := [(.rbx, nv), (.r12, .var 205)]

/-- After the first `eq_table`, the `Pool` for the second's call. -/
def et1 : Cut2 := dcut 2792 rE wE

/-- After `posix_memalign` (`lo8`'s block, 64-aligned, at 672 (252)): EAX its status (251); its size
`64 n8 + 2 · 64 n8` at 160, as the code computes it. -/
def pa : Cut2 :=
  let n64 : Sym := .bin .shl .W64 n8 (.lit 6)
  dcut 2807 ((.rax, .var 251) :: (.r14, n8) :: rE)
    (wE' ++ [⟨8, 160, 8, .bin .add .W64 n64 (.bin .mul .W64 n64 (.lit 2))⟩, ⟨8, 672, 8, .var 252⟩])

/-- `lo8`'s loop (`.LBB384_398`): the `Pool` (region `o0`, for the second `eq_table`'s call), eight
entries of `lo` (region `o0 + 1`, 192 bytes, read-only, at `lo`'s pointer plus RAX less 160) to one
`F192x8` (region `o0 + 2`, born, at the block plus RAX less 160), RAX the offset (253), RCX the turns
left (254). -/
def l8 : Cut2 :=
  let c := dcut 3110 ([(.rax, .var 253), (.rcx, .var 254), (.rdx, .var 249), (.r15, .var 252)] ++ rE)
    wE' (rs := [(255, 192), (256, 192)])
    (al := [(.bin .add .W64 (.var 249) (.var 253), o0 + 1, 160),
      (.bin .add .W64 (.var 252) (.var 253), (o0 + 2), 160)])
    (ro := [o0 + 1]) (born := [(o0 + 2)])
  { c with bounds := c.bounds ++ [(.bin .and .W64 (.ptr (o0 + 2) 0) (.lit 31), 1)] }

/-- After the second `eq_table` (`hi`, at 672: 263 to 265): R12 `lo`'s capacity, R14 `lo_bits`, R15
`lo8`'s block (252, `64` when empty). -/
def et2 : Cut2 :=
  qcut 3155 [(.r12, .var 248), (.r14, .var 262), (.r15, .var 252)]
    (wE' ++ [⟨8, 672, 8, .var 263⟩, ⟨8, 680, 8, .var 264⟩, ⟨8, 688, 8, .var 265⟩])

/-! ### The first messages: `trees.each_ref().map(|tree| tree.round_message(&eq))` -/

/-- The `SplitEq` at 1216 (80 bytes): `lo` (248 to 250), `hi` (263 to 265), `lo8` (its length `n8`,
block 252), `lo_bits` (262); `hi`'s pointer and length at 432 and 376, `lo_bits & 63` at 272 and the
mask `-1 << (lo_bits & 63)` at 456; the trees' states' addresses at 1344. -/
def wSE : List Write :=
  [⟨8, 1216, 8, .var 248⟩, ⟨8, 1224, 8, .var 249⟩, ⟨8, 1232, 8, .var 250⟩, ⟨8, 1240, 8, .var 263⟩,
    ⟨8, 1248, 8, .var 264⟩, ⟨8, 1256, 8, .var 265⟩, ⟨8, 1264, 8, n8⟩, ⟨8, 1272, 8, .var 252⟩,
    ⟨8, 1280, 8, n8⟩, ⟨8, 1288, 8, .var 262⟩, ⟨8, 432, 8, .var 264⟩, ⟨8, 376, 8, .var 265⟩,
    ⟨8, 280, 8, .var 249⟩, ⟨8, 288, 8, .var 250⟩,
    ⟨8, 272, 8, .bin .and .W32 (.var 262) (.lit 63)⟩,
    ⟨8, 456, 8, .bin .shl .W64 (.lit 18446744073709551615) (.bin .and .W32 (.var 262) (.lit 63))⟩,
    ⟨8, 1344, 8, .ptr 8 1808⟩, ⟨8, 1352, 8, .ptr 8 1912⟩, ⟨8, 1360, 8, .ptr 8 2016⟩]

/-- The words through the messages: the point, `D`, `layer - 2`, the round point, the trees' states'
copies at 1808, the `SplitEq`. -/
def wM : List Write :=
  drop wE' 0 1808 [] ++ wQ.filter (·.off ∉ [128]) ++ [⟨8, 2288, 8, rc⟩] ++ wR ++ wSE

/-- `lo_bits & 63` (R14 through the trees' loop, also at 272). -/
def loM : Sym := .bin .and .W32 (.var 262) (.lit 63)

/-- The trees' loop's head (`.LBB384_403`, directive 3207), at tree `k` (each tree its own cuts, so
that the tree's state is at a known offset): RDX `k`, RCX its state's address's slot. The messages
before it (`672 + 96 j`) are the invariant's, not words of the cut. -/
def tl (k : Nat) : Cut2 := qcut 3207 [(.rdx, .lit k), (.rcx, .ptr 8 (1344 + 8 * k)), (.r14, loM)] wM

/-! ### `vertical::message(&values, &ones, eq)` of tree `k` (logical rows at least `1024`) -/

/-- Tree `k`'s values' pointer and length, its coarsened runs' pointer and length. -/
def vp (k : Nat) : Sym := .var (219 + 3 * k)
def vl (k : Nat) : Sym := .var (220 + 3 * k)
def op (k : Nat) : Sym := .var (681 + 3 * k)
def ol (k : Nat) : Sym := .var (682 + 3 * k)

/-- The groups, `(len + 63) / 64`. -/
def groups (k : Nat) : Sym := .bin .shr .W64 (.bin .add .W64 (vl k) (.lit 63)) (.lit 6)

/-- The turn's words: the tree and its state's slot. -/
def wTurn (k : Nat) : List Write := [⟨8, 368, 8, .lit k⟩, ⟨8, 416, 8, .ptr 8 (1344 + 8 * k)⟩]

/-- `vertical::message`'s environment (at 1728, six words: the groups' word at 1680, the `SplitEq`,
the runs, the values) and `map_reduce`'s (at 2128: the environment, the reduction). -/
def wVM (k : Nat) : List Write :=
  [⟨8, 1680, 8, groups k⟩, ⟨8, 1728, 8, .ptr 8 1680⟩, ⟨8, 1736, 8, .ptr 8 1216⟩, ⟨8, 1744, 8, op k⟩,
    ⟨8, 1752, 8, ol k⟩, ⟨8, 1760, 8, vp k⟩, ⟨8, 1768, 8, vl k⟩, ⟨8, 2128, 8, .ptr 8 1728⟩,
    ⟨8, 2136, 8, .ptr 8 95⟩]

/-- The words of tree `k`'s vertical message. -/
def wVk (k : Nat) : List Write := wM ++ wTurn k ++ wVM k

/-- The tasks, `⌈groups / 32⌉` (257). -/
def tasks : Sym := .var 257

/-- `TOPOLOGY`'s counts (260, 259) summed: the threads (258). -/
def thr : Sym := .var 258

/-- The parallel path's start (`.LBB384_406`, directive 3242): more than `2048` values. -/
def vt (k : Nat) : Cut2 := qcut 3242 [(.r12, tasks)] (wVk k)

/-- After `TOPOLOGY`'s initialization on the parallel path (directive 4894). -/
def vti (k : Nat) : Cut2 := qcut 4894 [(.r12, tasks)] (wVk k)

/-- After the slots' `posix_memalign`: EAX its status (251), the block (645) at 1472. -/
def vpm (k : Nat) : Cut2 :=
  qcut 3267 [(.rax, .var 251), (.r14, thr), (.rbx, .var 259), (.r12, tasks)]
    (wVk k ++ [⟨8, 1472, 8, .var 645⟩, ⟨8, 128, 8, .var 260⟩])

/-! ### A dispatch: `map_reduce`'s slots, `IN_TASK`, the pool -/

/-- The slots' words: the block (645) at 224, its capacity at 96 (261), the first count at 128. -/
def wSl : List Write := [⟨8, 224, 8, .var 645⟩, ⟨8, 96, 8, .var 261⟩, ⟨8, 128, 8, .var 260⟩]

/-- A dispatch's sites: its slots' setup (`z`), the loops that clear the slots' tags (four at a time
`z4`, one at a time `z1`), the join (`zj`); `w` its words before the job's publication, `pub` the
publication's, `regs` the registers through the slots' setup (the block, the slots, the counts), `zr`
those at its start. -/
structure Disp where
  z : Nat
  z4 : Nat
  z1 : Nat
  zj : Nat
  w : List Write
  pub : List Write
  regs : List (Reg64 × Sym)
  zr : List (Reg64 × Sym) := regs

def Disp.zC (d : Disp) : Cut2 := dcut d.z d.zr d.w

/-- The registers of `regs` a call keeps (all but R8, the slots' block, which is at 224). -/
def Disp.saved (d : Disp) : List (Reg64 × Sym) := d.regs.filter (·.1 != .r8)

/-- Four tags at once: RSI the fourth slot's (region `o0 + 1`, born, four slots), RCX the slots done
(646), RDX the slots to do so (647), RAX the slots left over (648). -/
def Disp.z4C (d : Disp) : Cut2 :=
  dcut d.z4 (d.regs ++ [(.rsi, .ptr (o0 + 1) 384), (.rcx, .var 646), (.rdx, .var 647), (.rax, .var 648)])
    d.w (rs := [(649, 512)]) (born := [o0 + 1])

/-- One tag: at RCX plus RDX (region `o0 + 1`, born, 8 bytes), RAX the end (648). -/
def Disp.z1C (d : Disp) : Cut2 :=
  dcut d.z1 (d.regs ++ [(.rcx, .var 650), (.rdx, .var 651), (.rax, .var 648)]) d.w (rs := [(649, 8)])
    (born := [o0 + 1]) (al := [(.bin .add .W64 (.var 650) (.var 651), o0 + 1, 0)])

def Disp.zjC (d : Disp) : Cut2 := dcut d.zj d.regs d.w

/-- The job published (`IN_TASK` set): the slots' view at 1472 (the block, `1`, the slots), the block
at 224. -/
def wPub0 : List Write :=
  [⟨8, 1472, 8, .var 645⟩, ⟨8, 1480, 8, .lit 1⟩, ⟨8, 1488, 8, thr⟩, ⟨8, 224, 8, .var 645⟩]

/-- `vertical::message`'s dispatch of tree `k`: the job at 992 (the view, the environment at 2128). -/
def vd (k : Nat) : Disp :=
  { z := 3473, z4 := 3491, z1 := 3507, zj := 3512, w := wVk k ++ wSl.filter (·.off != 224),
    pub := [⟨8, 992, 8, .ptr 8 1472⟩, ⟨8, 1000, 8, .ptr 8 2128⟩] ++ wPub0,
    regs := [(.r8, .var 645), (.r14, thr), (.rbx, .var 259), (.r12, tasks)] }

/-- A cut of the dispatch after the job's publication, the words `w` over the dispatch's; `clr`: after
the join, `IN_TASK` clear. -/
def pcut (d : Disp) (i : Nat) (regs : List (Reg64 × Sym)) (w : List Write := []) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (clr : Bool := false) : Cut2 :=
  dcut i regs ((d.w ++ d.pub).filter
    (fun x ↦ !w.any fun y ↦ y.r == x.r && decide (y.off < x.off + x.n) && decide (x.off < y.off + y.n)) ++ w)
    rs al ro born (task := .lit (if clr then 0 else 1))

/-- The `Pool`'s address (229) plus `n`. -/
def pool (n : Nat) : Sym := if n = 0 then .var 229 else .bin .add .W64 (.var 229) (.lit n)

/-- R15 the `Pool`. -/
def p15 : Reg64 × Sym := (.r15, pool 0)

/-- The mutex's address at 160. -/
def w160 : List Write := [⟨8, 160, 8, pool 536⟩]

/-- From the lock on: the second count at 40, the slots at 56, the poison flag at 48 (268). -/
def wLk : List Write := w160 ++ [⟨8, 40, 8, .var 259⟩, ⟨8, 56, 8, thr⟩, ⟨8, 48, 4, .var 268⟩]

/-- The panic's payload (277, 276) kept at `po`, `pv`. -/
def wPay (po : Nat) (pv : Option Nat := none) : List Write :=
  ⟨8, po, 8, .var 277⟩ :: (pv.map fun o ↦ [⟨8, o, 8, .var 276⟩]).getD []

/-- The second count and the slots, in RBX and R14. -/
def r2 : List (Reg64 × Sym) := [(.rbx, .var 259), (.r14, thr)]

/-- The dispatch's cuts from `IN_TASK`'s test (`.LBB384_446`, `TOPOLOGY` ready) to the free of the
slots, `D` the directives of `vertical::message`'s. The accumulators of the slots' reduction are
ghosts 206 to 217, its offset 239 and end 240, the slot 241 (region `o0 + 1`, read-only, 104 bytes). -/
def Disp.cs (d : Disp) (D : Nat → Nat) : List Cut2 :=
  [pcut d (D 3528) d.saved, pcut d (D 4901) d.saved, pcut d (D 4908) d.saved,
    pcut d (D 4913) (d.saved ++ [p15]) w160, pcut d (D 4920) (d.saved ++ [p15]) w160,
    pcut d (D 3574) [p15] wLk,
    pcut d (D 4840) [p15, (.r12, .var 269), (.r14, .var 270), (.rbx, .var 271)] wLk
      (rs := [(272, 24), (273, 48)]) (ro := [(o0 + 1)])
      (al := [(.bin .add .W64 (.var 269) (.var 270), (o0 + 1), -24), (.load (o0 + 1) 0 8, (o0 + 2), 0)]),
    pcut d (D 4859) [p15, (.r12, .var 269), (.r14, .var 270), (.rbx, .var 271)] wLk,
    pcut d (D 3578) [p15] wLk,
    pcut d (D 3581) [p15, (.rax, .var 274), (.rdx, .lit 9223372036854775808), (.rbx, .var 259)] wLk,
    pcut d (D 3591) [p15, (.rax, .var 275), (.rbx, .var 259)] wLk,
    pcut d (D 4947) ([p15, (.r12, pool 544)] ++ r2) wLk,
    pcut d (D 4953) ([p15, (.r12, pool 544)] ++ r2) wLk,
    pcut d (D 5031) ([p15, (.r12, pool 544)] ++ r2) (wLk ++ wPay 1440 (some 464)),
    pcut d (D 4981) ([p15, (.r12, .var 276)] ++ r2) (wLk ++ wPay 1440),
    pcut d (D 5041) ([p15, (.r12, .var 276)] ++ r2) (wLk ++ wPay 1440),
    pcut d (D 4994) ([(.r12, .var 276), (.r15, .var 277)] ++ r2) wLk,
    pcut d (D 3651) r2,
    pcut d (D 3679) ([(.r12, .var 239), (.rcx, .var 240), (.rbx, .var 206), (.r10, .var 207),
        (.rdi, .var 208), (.r11, .var 210), (.r9, .var 211), (.rdx, .var 212), (.r8, .var 214),
        (.r14, .var 215), (.rsi, .var 216), (.r15, .var 217)])
      [⟨8, 160, 8, .var 209⟩, ⟨8, 128, 8, .var 213⟩] (rs := [(241, 104)]) (ro := [(o0 + 1)])
      (al := [(.bin .add .W64 (.var 645) (.var 239), (o0 + 1), 0)]) (clr := true),
    pcut d (D 3776) [] (clr := true),
    pcut d (D 3540) (d.saved ++ [p15])]

/-- The tree's turn's end (`.LBB384_402`, directive 3192): its message at 1120, 1088, 1152. -/
def tn (k : Nat) : Cut2 := qcut 3192 [(.r14, loM)] (wM ++ wTurn k)

/-- `vertical::message`'s serial path: the task (RBX, 241), the tasks (R12) and `lo_bits & 63` (R14)
at the loop's head (`.LBB384_417`) and after the call; the environment (not `map_reduce`'s) copied to
2336. -/
def vsW (k : Nat) : List Write :=
  wM ++ wTurn k ++ (wVM k).take 7 ++ [⟨8, 2336, 8, .ptr 8 1680⟩, ⟨8, 2344, 8, .ptr 8 1216⟩, ⟨8, 2352, 8, op k⟩, ⟨8, 2360, 8, ol k⟩,
    ⟨8, 2368, 8, vp k⟩, ⟨8, 2376, 8, vl k⟩]

def vs (k i : Nat) : Cut2 := qcut i [(.rbx, .var 241), (.r12, tasks), (.r14, loM)] (vsW k)

/-- Tree `k`'s vertical message's cuts. -/
def vCuts (k : Nat) : List Cut2 := [vt k, vti k, vpm k, vs k 3321, vs k 3327, (vd k).zC, (vd k).z4C, (vd k).z1C, (vd k).zjC] ++ (vd k).cs id

/-! ### `round_message_scalar(eq)` of tree `k` (logical rows below `1024`) -/

/-- The full pairs, `len / 8`. -/
def fp (k : Nat) : Sym := .bin .shr .W64 (vl k) (.lit 3)

/-- The scalar message's words: the full pairs at 1416, the state's address at 2312 and 96, the
identity (`coarsen(ones, 1)`, at 992: 242 to 244). -/
def wSk (k : Nat) : List Write :=
  wM ++ wTurn k ++ [⟨8, 1416, 8, fp k⟩, ⟨8, 2312, 8, .ptr 8 (1808 + 104 * k)⟩,
    ⟨8, 96, 8, .ptr 8 (1808 + 104 * k)⟩, ⟨8, 992, 8, .var 242⟩, ⟨8, 1000, 8, .var 243⟩,
    ⟨8, 1008, 8, .var 244⟩]

/-- After `coarsen` (and after `TOPOLOGY`'s initialization): RBX the values' length, R15 the full
pairs. -/
def sc (k i : Nat) : Cut2 := qcut i [(.rbx, vl k), (.r15, fp k), (.r14, loM)] (wSk k)

/-- The window's rows `R` (253, at 648), the windows (254, at 128), `full_pairs + R - 1` (255). -/
def wR' : List Write :=
  [⟨8, 648, 8, .var 253⟩, ⟨8, 1728, 8, .ptr 8 648⟩, ⟨8, 1736, 8, .ptr 8 1416⟩, ⟨8, 1744, 8, .ptr 8 992⟩,
    ⟨8, 1752, 8, .ptr 8 1216⟩, ⟨8, 1760, 8, .ptr 8 2312⟩, ⟨8, 128, 8, .var 254⟩]

/-- The windows' registers: RBX the values' length, RCX `full_pairs + R - 1`, R12 `R`, R14 `lo_bits`. -/
def rW (k : Nat) : List (Reg64 × Sym) := [(.rbx, vl k), (.rcx, .var 255), (.r12, .var 253), (.r14, loM)]

/-- The parallel path (`.LBB384_422`, at least `16384` values), and after `TOPOLOGY`'s
initialization (the job's environment at 1680). -/
def sp (k : Nat) : Cut2 := qcut 3376 (rW k) (wSk k ++ wR')
def sp' (k : Nat) : Cut2 :=
  qcut 4897 ((rW k).filter (·.1 != .rcx)) (wSk k ++ wR' ++ [⟨8, 40, 8, .var 255⟩, ⟨8, 1680, 8, .ptr 8 1728⟩,
    ⟨8, 1688, 8, .ptr 8 95⟩])

/-- The serial path (`.LBB384_428`). -/
def ss (k : Nat) : Cut2 := qcut 3421 (rW k) (wSk k ++ wR')

/-- The serial windows' loop (`.LBB384_430`) and after `round_message_scalar`'s window: R15 the window
(256), R12 the windows; the environment copied to 2336. -/
def sl (k i : Nat) : Cut2 :=
  qcut i [(.rbx, vl k), (.r15, .var 256), (.r12, .var 254), (.r14, loM)]
    (wSk k ++ wR' ++ [⟨8, 2336, 8, .ptr 8 648⟩, ⟨8, 2344, 8, .ptr 8 1416⟩, ⟨8, 2352, 8, .ptr 8 992⟩,
      ⟨8, 2360, 8, .ptr 8 1216⟩, ⟨8, 2368, 8, .ptr 8 2312⟩])

/-- After the slots' `posix_memalign`: the job's words, `TOPOLOGY`'s counts at 48 and 160. -/
def wSP (k : Nat) : List Write :=
  wSk k ++ wR' ++ [⟨8, 40, 8, .var 255⟩, ⟨8, 1680, 8, .ptr 8 1728⟩, ⟨8, 1688, 8, .ptr 8 95⟩,
    ⟨8, 48, 8, .var 260⟩, ⟨8, 160, 8, thr⟩]

def spm (k : Nat) : Cut2 := qcut 3410 [(.rax, .var 251), (.rbx, vl k), (.r14, .var 259), (.r12, .var 253)] (wSP k ++ [⟨8, 1472, 8, .var 645⟩])

/-- `round_message_scalar`'s dispatch of tree `k`: the job at 2128 (the view, the environment at 1680);
the slots at 56 (690: zero when there are none), in RAX at the setup's start, then in R15. -/
def sd (k : Nat) : Disp :=
  { z := 3787, z4 := 3806, z1 := 3822, zj := 3827, w := wSP k ++ [⟨8, 56, 8, .var 690⟩],
    pub := [⟨8, 2128, 8, .ptr 8 1472⟩, ⟨8, 2136, 8, .ptr 8 1680⟩] ++ wPub0,
    regs := [(.r8, .var 645), (.r15, thr), (.r14, .var 259), (.rbx, vl k), (.r12, .var 253)],
    zr := [(.r8, .var 645), (.rax, thr), (.r14, .var 259), (.rbx, vl k), (.r12, .var 253)] }

/-- The scalar dispatch's cuts after the job's publication (its registers differ from
`vertical::message`'s): R15 the `Pool`, the lock's address at 1440, the second count at 464, the
values' length at 216, the poison flag at 40 (268); the reduction's accumulators ghosts 206 to 217,
its offset 239 and end 240, the slot 241. -/
def sdCs (k : Nat) : List Cut2 :=
  let d := sd k
  let w216 : List Write := [⟨8, 216, 8, vl k⟩]
  let w40 : List Write := w216 ++ [⟨8, 40, 4, .var 268⟩]
  let wL : List Write := w216 ++ [⟨8, 1440, 8, pool 536⟩, ⟨8, 464, 8, .var 259⟩, ⟨8, 40, 4, .var 268⟩]
  let r14 : Reg64 × Sym := (.r14, .var 259)
  [pcut d 3843 d.saved, pcut d 4904 d.saved, pcut d 4928 d.saved w216,
    pcut d 4932 (d.saved.filter (fun q ↦ q.1 != .r15 && q.1 != .r12) ++ [p15, (.r12, pool 536)]) w216,
    pcut d 4938 (d.saved.filter (fun q ↦ q.1 != .r15 && q.1 != .r12) ++ [p15, (.r12, pool 536)]) w216,
    pcut d 3890 [p15] wL,
    pcut d 4869 [p15, (.r14, .var 269), (.rbx, .var 270), (.r12, .var 271)] wL
      (rs := [(272, 24), (273, 48)]) (ro := [o0 + 1])
      (al := [(.bin .add .W64 (.var 269) (.var 270), o0 + 1, -24), (.load (o0 + 1) 0 8, o0 + 2, 0)]),
    pcut d 4887 [p15, (.r14, .var 269), (.rbx, .var 270), (.r12, .var 271)] wL,
    pcut d 3893 [p15] wL,
    pcut d 3895 [p15, (.rax, .var 274), (.rdx, .lit 9223372036854775808)] wL,
    pcut d 3905 [p15, (.rax, .var 275)] wL,
    pcut d 4961 [p15, (.r12, pool 544), r14] wL,
    pcut d 4967 [p15, (.r12, pool 544), r14] wL,
    pcut d 5051 [p15, (.r12, pool 544), r14] (wL ++ wPay 128 (some 336)),
    pcut d 5008 [p15, (.r12, .var 276), r14] (wL ++ wPay 128),
    pcut d 5061 [p15, (.r12, .var 276), r14] (wL ++ wPay 128),
    pcut d 5021 [(.r12, .var 276), (.r15, .var 277), r14] wL,
    pcut d 3965 [r14, (.r15, thr)] w40,
    pcut d 3993 [(.r15, .var 239), (.rcx, .var 240), (.r11, .var 206), (.r10, .var 207),
        (.rdi, .var 208), (.r12, .var 210), (.r8, .var 211), (.rdx, .var 212), (.r9, .var 214),
        (.rbx, .var 215), (.r14, .var 216), (.rsi, .var 217)]
      (w40 ++ [⟨8, 160, 8, .var 209⟩, ⟨8, 128, 8, .var 213⟩]) (rs := [(241, 104)]) (ro := [o0 + 1])
      (al := [(.bin .add .W64 (.var 645) (.var 239), o0 + 1, 0)]) (clr := true),
    pcut d 4091 [] (w40 ++ [⟨8, 160, 8, .var 209⟩]) (clr := true),
    pcut d 3856 (d.saved.filter (·.1 != .r15) ++ [p15]) w216]

/-! ### The odd tail: `eq.sum(full_pairs..full_pairs + 1, …)` (ghosts 600 on) -/

/-- The tail's start (`.LBB384_526`, directive 4094): RBX the values' length, R14 `lo_bits & 63`. -/
def ta (k : Nat) : Cut2 := qcut 4094 [(.rbx, vl k), (.r14, loM)] (wSk k)

/-- A lane list of ghosts from `g`. -/
def lanes (g n : Nat) : List Sym := (List.range n).map fun j ↦ .var (g + j)

/-- The tail's words: the values' pointer plus 88 at 408, the values' length at 216, the range's end
at 424; the state's address at 96 overwritten (the block's sums). -/
def wTa (k : Nat) : List Write :=
  (wSk k).filter (·.off != 96) ++ [⟨8, 408, 8, .bin .add .W64 (.lit 88) (vp k)⟩, ⟨8, 216, 8, vl k⟩,
    ⟨8, 424, 8, .bin .add .W64 (fp k) (.lit 1)⟩]

/-- The blocks' loop (`.LBB384_529`): RDX the block's first pair (612), RCX the range's end; YMM4,
YMM2, YMM1 the message so far (600 to 611). -/
def tb (k : Nat) : Cut2 :=
  { qcut 4111 [(.rdx, .var 612), (.rcx, .bin .add .W64 (fp k) (.lit 1)), (.r14, loM), (.rbx, vl k)] (wTa k) with
    vregs := [(.mm4, lanes 600 4), (.mm2, lanes 604 4), (.mm1, lanes 608 4)] }

/-- The block's words: the message so far at 2464 to 2552 (600 to 611), the block (448), its end
(440) and the range's end within it (296, ghost 613), over the block's first pair (612). -/
def wTb (k : Nat) : List Write :=
  let b : Sym := .bin .shr .W64 (.var 612) loM
  let e : Sym := .bin .shl .W64 (.bin .add .W64 b (.lit 1)) loM
  wTa k ++ (List.range 12).map (fun j ↦ ⟨8, 2464 + 8 * j, 8, .var (600 + j)⟩) ++
    [⟨8, 448, 8, b⟩, ⟨8, 440, 8, e⟩,
      ⟨8, 296, 8, .var 613⟩]

/-- The pair's low index, `pair & (2^lo_bits - 1)` (`andn` of the mask at 456), over the pair (616). -/
def lowIx : Sym :=
  .bin .and .W64 (.un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) loM)) (.var 616)

/-- `lo[pair & mask]`'s address. -/
def loAt : Sym :=
  .bin .add .W64 (.var 249) (.bin .mul .W64 (.bin .add .W64 lowIx (.bin .mul .W64 lowIx (.lit 2))) (.lit 8))

/-- The pairs' loop (`.LBB384_531`): the pair (RDX, 616), the block's end in RAX; the sums so far in
registers (615, 617 to 625, 644), words (626 to 631) and vector registers (632 to 643). -/
def tp (k : Nat) : Cut2 :=
  { qcut 4148 [(.rax, .var 644), (.rbx, vl k), (.rcx, .var 615), (.rdx, .var 616), (.rsi, .var 617),
      (.rdi, .var 618), (.r8, .var 619), (.r9, .var 620), (.r10, .var 621), (.r11, .var 622),
      (.r12, .var 623), (.r14, .var 624), (.r15, .var 625)]
      (wTb k ++ [⟨8, 40, 8, .var 626⟩, ⟨8, 48, 8, .var 627⟩, ⟨8, 96, 8, .var 628⟩, ⟨8, 104, 8, .var 629⟩,
        ⟨8, 224, 8, .var 630⟩, ⟨8, 232, 8, .var 631⟩]) (rs := [(652, 24), (653, 96)]) (ro := [o0, o0 + 1])
        (al := [(loAt, o0, 0), (.var 622, o0 + 1, 88)]) with
    vregs := [(.mm14, lanes 632 2), (.mm7, lanes 634 2), (.mm8, lanes 636 2), (.mm12, lanes 638 2),
      (.mm9, lanes 640 4)] }

/-- The block's `hi` row's address, `hi + 24 · block` (`hi`'s pointer 264, the block `pair >> lo_bits`). -/
def hiAt : Sym :=
  let b : Sym := .bin .shr .W64 (.var 612) loM
  .bin .add .W64 (.var 264) (.bin .mul .W64 (.bin .add .W64 b (.bin .mul .W64 b (.lit 2))) (.lit 8))

/-- The block's end (`.LBB384_538`, after `hi`'s bounds check, directive 4622): RDI the block; the
block's sums in vector registers (654 to 673) and words (675 to 678; 480 written back unchanged, the second clone's
block, `R.wClones`); `hi`'s row
(region `o0`, 24 bytes, read-only, ghost 679). -/
def th (k : Nat) : Cut2 :=
  { qcut 4622 [(.rbx, vl k), (.rdi, .bin .shr .W64 (.var 612) loM)]
      (wTb k ++ [⟨8, 96, 8, .var 675⟩, ⟨8, 104, 8, .var 676⟩, ⟨8, 224, 8, .var 677⟩, ⟨8, 232, 8, .var 678⟩]) (rs := [(679, 24)]) (ro := [o0]) (al := [(hiAt, o0, 0)]) with
    vregs := [(.mm9, lanes 654 4), (.mm10, lanes 658 4), (.mm4, lanes 662 2), (.mm8, lanes 664 2),
      (.mm12, lanes 666 2), (.mm11, lanes 668 2), (.mm14, lanes 670 2), (.mm7, lanes 672 2)] }

/-- After the identity's `free` (directive 4830): R14 `lo_bits & 63`. -/
def tf (k : Nat) : Cut2 := qcut 4830 [(.r14, loM)] (wM ++ wTurn k)

/-- The messages kept and the `SplitEq` dropped (`.LBB384_582` on): after each `free`; the words the
messages' moves (5067 to 5140) overwrite dropped. -/
def fin (i : Nat) : Cut2 :=
  qcut i [] (wM.filter fun w ↦ w.off ∉ [32, 80, 216, 272, 280, 288, 296, 304, 328, 352, 368, 376, 384, 408,
    416, 424, 432, 440, 448, 456, 512, 528, 536, 544, 552, 560, 568, 576, 608, 1088, 1120, 1152, 2208, 2464,
    2496, 2528])

/-- Tree `k`'s turn's cuts. -/
def turn (k : Nat) : List Cut2 :=
  [tl k, tn k] ++ vCuts k ++ [sc k 3283, sc k 4890, sp k, sp' k, ss k, sl k 3438, sl k 3444, spm k,
    (sd k).zC, (sd k).z4C, (sd k).z1C, (sd k).zjC] ++ sdCs k ++ [ta k, tb k, tp k, th k, tf k]

/-- `Q`'s cuts. -/
def all : List Cut2 :=
  [qs] ++ [n0, n1, n2].flatMap (fun n ↦ [n.hC, n.rvC, n.fC, n.l4C, n.l1C, n.l0C, n.jC]) ++ [mc] ++
    [c0, c1, c2].flatMap Co.cuts ++ [rp, se, et1, pa, l8, et2] ++ (List.range 3).flatMap turn ++
    [fin 5145, fin 5151, fin 5157]

/-- `Q`'s walks' stops: its cuts' directives, `CH`'s entry (2689), `RL`'s head (5159), the panics. -/
def stops : List Nat := (all.map (fun c : Cut2 ↦ c.i) ++ [2689, 5159] ++ qPanics).dedup

end Q

end

end ProverAsm.Bus.X64.Products
