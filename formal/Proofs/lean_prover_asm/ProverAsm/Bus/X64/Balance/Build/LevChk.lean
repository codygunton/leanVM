module

public import ProverAsm.Bus.X64.Balance.Build.Cuts
public import ProverAsm.Bus.X64.Balance.LeafChk

/-!
# `prove_balance`'s levels (1195 to 1584): what each walk's leaves are

From 1195 the code allocates the six levels' buffers (`__rust_alloc(24 m, 8)`, each from a cut at its call,
1215 to 1549, RDI a nonzero size), then sets up the shapes' scan (1584). Every walk keeps the blocks' `Vec` in the
frame (`vecKeys`: its length at `16(%rsp)` and `664(%rsp)`, its buffer at `656(%rsp)`). `walkL A es lv` says what each
leaf `lv[i]` of the walk from `A` is (`es[i]`, `LeafL`), and checks it (`leafL`); every leaf but a panic writes only
the frame (`frameOnly`):

- `.stop`: a panic (`leafOk A .stop`);
- `.scan`: the edge to the scan's head `c1584`, its registers the `Vec`'s bytes, buffer and end (`scanKeys`);
- `.go n`: an edge to a later cut `levCuts[n]`; at a call's cut (RDI its ghost `j`) the size tested nonzero (`nzIn`);
- `.alloc n`: from a call's cut (RDI its ghost `j`, RSI `8`) the call of `__rust_alloc`, back at a later cut
  `levCuts[n]`, the cut's return point.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The blocks' `Vec` in the frame: its length at `16(%rsp)` (ghost 1002), its buffer and length at `656(%rsp)` and
`664(%rsp)` (1082, 1083). -/
def vecKeys : List (Nat × Sym) := [(1002, .var 1002), (1082, .var 1082), (1083, .var 1083)]

/-- At the scan's head: RAX (ghost 31) the blocks' bytes, R12 (32) the buffer, R13 (33) its end; the `Vec` kept. -/
def scanKeys : List (Nat × Sym) :=
  [(31, .bin .mul .W64 (.var 1002) (.lit 88)), (32, .var 1082),
    (33, .bin .add .W64 (.var 1082) (.bin .mul .W64 (.var 1002) (.lit 88))), (1082, .var 1082), (1083, .var 1083)]

/-- The ghosts `σ` sets as `ks` says. -/
def keysOk (σ : List (Nat × Sym)) (ks : List (Nat × Sym)) : Bool := ks.all fun q => sv σ q.1 == q.2

/-- The conditions `cs` tested `R` nonzero (`test R, R; je`). -/
def nzIn (cs : List (SBool × Bool)) (R : Sym) : Bool :=
  cs.contains (.cmp .eq .W64 (.bin .and .W64 R R) (.lit 0), false)

/-- The leaf writes only the frame (region 0). -/
def frameOnly (lf : Leaf) : Bool := (limOf lf.S).all (·.1 == 0)

/-- The levels' cuts, each with its RDI's ghost at a call's cut. -/
def levCuts : List (Cut2 × Option Nat) :=
  [(c1195, none), (c1215, some 32), (c1216, none), (c1240, some 32), (c1241, none), (c1280, some 31), (c1281, none),
    (c1356, some 32), (c1357, none), (c1389, some 32), (c1390, none), (c1431, some 32), (c1432, none),
    (c1475, some 32), (c1476, none), (c1507, some 32), (c1508, none), (c1549, some 32), (c1550, none)]

/-- What a leaf of the levels' walks is: a panic, the edge to the scan's head, an edge to a later cut
`levCuts[n]`, the call of `__rust_alloc` back at a later cut `levCuts[n]`. -/
inductive LeafL
  | stop
  | scan
  | go (n : Nat)
  | alloc (n : Nat)

/-- The leaf `lf` of a walk from `A` (RDI's ghost `jA` at a call's cut) is `e`. -/
def leafL (A : Cut2) (jA : Option Nat) : LeafL → Leaf → Bool
  | .stop, lf => leafOk A .stop lf
  | .scan, lf => leafOk A (.edge c1584 7) lf && frameOnly lf && keysOk (sigmaOf A c1584 lf.S) scanKeys
  | .go n, lf => match levCuts[n]? with
    | some (B, j) => leafOk A (.edge B 7) lf && frameOnly lf && keysOk (sigmaOf A B lf.S) vecKeys && decide
        (A.i < B.i) &&
        j.all fun j => nzIn lf.conds (sv (sigmaOf A B lf.S) j)
    | none => false
  | .alloc n, lf => match levCuts[n]?, jA with
    | some (B, none), some j => leafOk A (.callTo { B := B, p := 7, res := [(.rax, 31)] }) lf && frameOnly lf &&
        lf.stop == .call ProverAsm.Runtime.rustAllocLabel B.i &&
        keysOk (sigmaOf A B lf.S (exOf [(.rax, 31)] [])) vecKeys && lf.S.reg .rdi == some (.var j) &&
        lf.S.reg .rsi == some (.lit 8) && decide (A.i < B.i) && decide (A.ret = B.i)
    | _, _ => false

/-- **The leaves `lv` of a walk from `A`** are `es`, one by one. -/
def walkL (A : Cut2) (jA : Option Nat) (es : List LeafL) (lv : List Leaf) : Bool :=
  es.length == lv.length && (es.zip lv).all fun q => leafL A jA q.1 q.2

end

end ProverAsm.Bus.X64.Balance
