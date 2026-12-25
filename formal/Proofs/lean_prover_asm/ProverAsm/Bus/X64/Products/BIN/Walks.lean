module

public import ProverAsm.Bus.X64.Products.R.Walks
public import ProverAsm.Bus.X64.Products.Q.Cuts
public import ProverAsm.Bus.X64.Products.BIN.Fold
public meta import ProverAsm.Bus.X64.Products.R.Walks
public meta import ProverAsm.Bus.X64.Products.Q.Cuts

/-!
# `gkr::prove_products_with`: `BIN`'s walks and their edges

A walk from each cut of `BIN` (`BIN.stops`) but the pushes' (`BIN/PushWalks`), and each leaf at a cut
checked: the edges (`edgeOk2`) under the ghosts the leaf gives the next cut (`srcσ`), the calls of
`duplex` (`λ`'s), of `malloc(24)` (RAX the new point's block, ghost 181) and of `free`. An even layer
goes to `Q`'s `qs` (2039, from `BIN.hd` or `BIN.dl`: RBX the point's length, R14 the layer). A leaf
at a panic's call of a stop entry reaches it by `panic_site` (`Products/Stops`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

namespace BIN

@[expose] public section

/-- The `j`th push's cuts. -/
abbrev P (j : Nat) : Push := pushes.getD j ⟨0, 0, 0, 0, 0, 0⟩

/-- A word of the local area at `o` as ghost `g`, for each `(g, o)`. -/
def words (l : List (Nat × Nat)) : List (Nat × Src) := l.map fun q => (q.1, .word q.2)

/-- The layer below's `Vec`s: `below t` less 16 (`ptr_t + 24 (layer - 1)`). -/
def belowσ : List (Nat × Src) :=
  [(129, .lit (.bin .add .W64 (below 0) (.lit 18446744073709551600))),
    (130, .lit (.bin .add .W64 (below 1) (.lit 18446744073709551600))),
    (131, .lit (.bin .add .W64 (below 2) (.lit 18446744073709551600)))]

/-- A tree's nodes: RAX the left, RCX the right. -/
def nodeσ (t : Nat) : List (Nat × Src) := [(132 + 2 * t, .reg .rax), (133 + 2 * t, .reg .rcx)]

/-- Into the loop: the point empty (cap `0`, dangling pointer `8`, length `0`), R14 the layer. -/
def σBinLp : List (Nat × Src) := [(150, .lit (.lit 0)), (151, .lit (.lit 8)), (152, .reg .r14), (153, .lit (.lit 0))]

/-- The edge into `lb`: the layer below's `Vec` headers, `ptr_t + 24 layer - 24`. -/
def σLbS : List (Nat × Sym) :=
  [(129, .bin .add .W64 (below 0) (.lit 18446744073709551600)),
    (130, .bin .add .W64 (below 1) (.lit 18446744073709551600)),
    (131, .bin .add .W64 (below 2) (.lit 18446744073709551600))]

/-- Into the head from the loop's: R12 `24 layer - 8`, RBX the point's length. -/
def σLpHd : List (Nat × Src) := [(154, .reg .r12), (153, .reg .rbx)]

/-- Into the head after a binary layer: the point `vec![challenge]` (cap `1`), R14 the layer, RBX
the point's length, R12 `24 layer - 8`. -/
def σNxHd : List (Nat × Src) := [(150, .lit (.lit 1)), (152, .reg .r14), (153, .reg .rbx), (154, .reg .r12)]

/-- The result after the last binary layer: RAX, R15 the point's cap and pointer. -/
def σNxRes : List (Nat × Src) := [(150, .reg .rax), (151, .reg .r15)]

def σLbT0 : List (Nat × Src) := nodeσ 0 ++ [(155, .word 128)]

def σT0T1 : List (Nat × Src) :=
  nodeσ 1 ++ words [(160, 96), (161, 160), (162, 224), (165, 48)] ++ [(163, .reg .rbx), (164, .reg .r14)]

def σT1T2 : List (Nat × Src) :=
  nodeσ 2 ++ words [(166, 1440), (167, 56), (168, 40), (169, 336), (171, 464)] ++ [(170, .reg .r15)]

/-- Tree 2's nodes' lanes in the frame. -/
def wT2σ : List (Nat × Src) := words [(172, 384), (173, 392), (174, 304), (175, 352), (176, 360), (177, 512)]

/-- The challenge at 672. -/
def σChl : List (Nat × Src) := words [(178, 672), (179, 680), (180, 688)]

/-- The challenge, `duplex`'s memory result. -/
def chlM : List (Nat × Nat × Nat) := [(8, 672, 178), (8, 680, 179), (8, 688, 180)]

/-- Into `Q`: RBX the point's length, R14 the layer. -/
def σQs : List (Nat × Src) := [(200, .reg .rbx), (201, .reg .r14)]

/-- After the new point: R15 its block, the layer below at 128. -/
def σNx : List (Nat × Src) := [(151, .reg .r15), (152, .word 128)]

end

sym_walk wkBin := run code jumpTargets BIN.stops Products.bin.i Products.bin.S
sym_walk wkLp := run code jumpTargets BIN.stops lp.i lp.S
sym_walk wkNx := run code jumpTargets BIN.stops nx.i nx.S
sym_walk wkHd := run code jumpTargets BIN.stops hd.i hd.S
sym_walk wkDl := run code jumpTargets BIN.stops dl.i dl.S
sym_walk wkLb := run code jumpTargets BIN.stops lb.i lb.S
sym_walk wkT0 := run code jumpTargets BIN.stops t0.i t0.S
sym_walk wkT1 := run code jumpTargets BIN.stops t1.i t1.S
sym_walk wkT2 := run code jumpTargets BIN.stops t2.i t2.S
sym_walk wkT0One := run code jumpTargets BIN.stops t0One.i t0One.S
sym_walk wkT1One := run code jumpTargets BIN.stops t1One.i t1One.S
sym_walk wkT2One := run code jumpTargets BIN.stops t2One.i t2One.S
sym_walk wkChl := run code jumpTargets BIN.stops chl.i chl.S
sym_walk wkMl := run code jumpTargets BIN.stops ml.i ml.S
sym_walk wkMk := run code jumpTargets BIN.stops mk.i mk.S
sym_walk wkFr := run code jumpTargets BIN.stops fr.i fr.S

public section

theorem okBinLp : edgeOk2 (srcσ wkBin.S0 σBinLp) Products.bin lp 26 wkBin.S0 R.lims = true := by
  decide +kernel

/-- `bin → lp`: the ghosts (the point empty, the layer `D`), the leaf writing only the stack and not
the values at 2944. -/
theorem binLp : srcσ wkBin.S0 σBinLp = [(150, .lit 0), (151, .lit 8), (152, .var 26), (153, .lit 0)] ∧
    writesWithin wkBin.S0 R.stk = true ∧ ∀ i < 72, findWrite 8 (2944 + i) wkBin.S0.mem = none := by
  decide +kernel

theorem okLpHd : edgeOk2 (srcσ wkLp.S0 σLpHd) lp hd 26 wkLp.S0 R.lims = true := by
  decide +kernel

/-- `lp → hd`: the ghosts (R12 `24 layer - 8`, RBX the point's length), the leaf writing only the
stack and not the values at 2944. -/
theorem lpHd : srcσ wkLp.S0 σLpHd = [(154, .bin .add .W64 (.bin .mul .W64 (.bin .add .W64 (.var 152)
      (.bin .mul .W64 (.var 152) (.lit 2))) (.lit 8)) (.lit 18446744073709551608)), (153, .var 153)] ∧
    writesWithin wkLp.S0 R.stk = true ∧ ∀ i < 72, findWrite 8 (2944 + i) wkLp.S0.mem = none := by
  decide +kernel

theorem okNxHd : edgeOk2 (srcσ wkNx.S0 σNxHd) nx hd 26 wkNx.S0 R.lims = true := by
  decide +kernel

theorem okNxRes : edgeOk2 (srcσ wkNx.S0 σNxRes) nx res 25 wkNx.S0 R.lims = true := by
  decide +kernel

theorem okHdLb : edgeOk2 (srcσ wkHd.S1 belowσ) hd lb 26 wkHd.S1 R.lims = true := by
  decide +kernel

theorem okDlLb : edgeOk2 (srcσ wkDl.S0 belowσ) dl lb 26 wkDl.S0 R.lims = true := by
  decide +kernel

/-- Into the nodes' cuts: `lb`'s leaves at tree 0's (`S2` one node, `S3` two), each node cut's at the
next tree's; the leaves write only the stack. -/
theorem okLbT0 : edgeOk2 (srcσ wkLb.S3 σLbT0) lb t0 29 wkLb.S3 R.stk = true := by decide +kernel
theorem okLbT0One : edgeOk2 (srcσ wkLb.S2 σLbT0) lb t0One 29 wkLb.S2 R.stk = true := by decide +kernel
theorem okT0T1 : edgeOk2 (srcσ wkT0.S3 σT0T1) t0 t1 29 wkT0.S3 R.stk = true := by decide +kernel
theorem okT0T1One : edgeOk2 (srcσ wkT0.S2 σT0T1) t0 t1One 29 wkT0.S2 R.stk = true := by decide +kernel
theorem okT0OneT1 : edgeOk2 (srcσ wkT0One.S3 σT0T1) t0One t1 29 wkT0One.S3 R.stk = true := by decide +kernel
theorem okT0OneT1One : edgeOk2 (srcσ wkT0One.S2 σT0T1) t0One t1One 29 wkT0One.S2 R.stk = true := by
  decide +kernel
theorem okT1T2 : edgeOk2 (srcσ wkT1.S3 σT1T2) t1 t2 29 wkT1.S3 R.stk = true := by decide +kernel
theorem okT1T2One : edgeOk2 (srcσ wkT1.S2 σT1T2) t1 t2One 29 wkT1.S2 R.stk = true := by decide +kernel
theorem okT1OneT2 : edgeOk2 (srcσ wkT1One.S3 σT1T2) t1One t2 29 wkT1One.S3 R.stk = true := by decide +kernel
theorem okT1OneT2One : edgeOk2 (srcσ wkT1One.S2 σT1T2) t1One t2One 29 wkT1One.S2 R.stk = true := by
  decide +kernel

/-- The nodes' edges' ghosts. -/
theorem srcNodes :
    srcσ wkLb.S3 σLbT0 = [(132, .load 26 8 8), (133, .bin .add .W64 (.load 26 8 8) (.lit 24)),
      (155, .bin .add .W64 (.var 152) (.lit 18446744073709551615))] ∧
    srcσ wkLb.S2 σLbT0 = [(132, .load 26 8 8), (133, .label ProverAsm.Statement.Bus.oneLabel),
      (155, .bin .add .W64 (.var 152) (.lit 18446744073709551615))] ∧
    srcσ wkT0.S3 σT0T1 = [(134, .load 27 8 8), (135, .bin .add .W64 (.load 27 8 8) (.lit 24)), (160, .load 29 0 8),
      (161, .load 29 8 8), (162, .load 29 16 8), (165, .load 30 16 8), (163, .load 30 0 8), (164, .load 30 8 8)] ∧
    srcσ wkT0.S2 σT0T1 = [(134, .load 27 8 8), (135, .label ProverAsm.Statement.Bus.oneLabel), (160, .load 29 0 8),
      (161, .load 29 8 8), (162, .load 29 16 8), (165, .load 30 16 8), (163, .load 30 0 8), (164, .load 30 8 8)] ∧
    srcσ wkT0One.S3 σT0T1 = [(134, .load 27 8 8), (135, .bin .add .W64 (.load 27 8 8) (.lit 24)),
      (160, .load 29 0 8), (161, .load 29 8 8), (162, .load 29 16 8), (165, .lit 0), (163, .lit 1), (164, .lit 0)] ∧
    srcσ wkT0One.S2 σT0T1 = [(134, .load 27 8 8), (135, .label ProverAsm.Statement.Bus.oneLabel),
      (160, .load 29 0 8), (161, .load 29 8 8), (162, .load 29 16 8), (165, .lit 0), (163, .lit 1), (164, .lit 0)] ∧
    srcσ wkT1.S3 σT1T2 = [(136, .load 28 8 8), (137, .bin .add .W64 (.load 28 8 8) (.lit 24)), (166, .load 29 0 8),
      (167, .load 29 8 8), (168, .load 29 16 8), (169, .load 30 0 8), (171, .load 30 16 8), (170, .load 30 8 8)] ∧
    srcσ wkT1.S2 σT1T2 = [(136, .load 28 8 8), (137, .label ProverAsm.Statement.Bus.oneLabel), (166, .load 29 0 8),
      (167, .load 29 8 8), (168, .load 29 16 8), (169, .load 30 0 8), (171, .load 30 16 8), (170, .load 30 8 8)] ∧
    srcσ wkT1One.S3 σT1T2 = [(136, .load 28 8 8), (137, .bin .add .W64 (.load 28 8 8) (.lit 24)),
      (166, .load 29 0 8), (167, .load 29 8 8), (168, .load 29 16 8), (169, .lit 1), (171, .lit 0), (170, .lit 0)] ∧
    srcσ wkT1One.S2 σT1T2 = [(136, .load 28 8 8), (137, .label ProverAsm.Statement.Bus.oneLabel),
      (166, .load 29 0 8), (167, .load 29 8 8), (168, .load 29 16 8), (169, .lit 1), (171, .lit 0), (170, .lit 0)] := by
  decide +kernel

/-- Tree 2's nodes copied to the frame (`t2 → t2x`, `t2One → t2x`): their limbs, the second node's
the identity's when the level stores one; the leaves write only the stack. -/
theorem okT2T2x : edgeOk2 (srcσ wkT2.S1 wT2σ) t2 t2x 26 wkT2.S1 R.stk = true ∧
    edgeOk2 (srcσ wkT2One.S1 wT2σ) t2One t2x 26 wkT2One.S1 R.stk = true ∧
    srcσ wkT2.S1 wT2σ = [(172, .load 29 0 8), (173, .load 29 8 8), (174, .load 29 16 8), (175, .load 30 0 8),
      (176, .load 30 8 8), (177, .load 30 16 8)] ∧
    srcσ wkT2One.S1 wT2σ = [(172, .load 29 0 8), (173, .load 29 8 8), (174, .load 29 16 8), (175, .lit 1),
      (176, .lit 0), (177, .lit 0)] := by
  decide +kernel

theorem okMlMk : edgeOk2 (srcσ wkMl.S1 []) ml mk 26 wkMl.S1 R.lims = true := by
  decide +kernel

theorem okMkNx : edgeOk2 (srcσ wkMk.S0 σNx) mk nx 26 wkMk.S0 R.lims = true := by
  decide +kernel

theorem okFrNx : edgeOk2 (srcσ wkFr.S0 σNx) fr nx 26 wkFr.S0 R.lims = true := by
  decide +kernel

/-- `ml → mk`, the block not null: no ghost loaded, the leaf writing only the stack and not the
values at 2944. -/
theorem mlMk : srcσ wkMl.S1 [] = [] ∧ writesWithin wkMl.S1 R.stk = true ∧
    ∀ i < 72, findWrite 8 (2944 + i) wkMl.S1.mem = none := by
  decide +kernel

/-- `mk → nx`, the old point of capacity `0` (nothing to free): R15 the new block (own region 1),
the layer below (`128(%rsp)`, ghost 155); the leaf stores the challenge's limbs (ghosts 178 to 180) in
the block and writes nothing else. -/
theorem mkNx : srcσ wkMk.S0 σNx = [(151, .ptr (own 1) 0), (152, .var 155)] ∧
    (∀ j < 3, ∀ t < 8, findWrite (own 1) (8 * j + t) wkMk.S0.mem = some (.var (178 + j), t)) ∧
    writesWithin wkMk.S0 [(own 1, 0, 24)] = true ∧ ∀ i < 72, findWrite 8 (2944 + i) wkMk.S0.mem = none := by
  decide +kernel

/-- `nx → hd` and `nx → res`: the point `vec![y]` (capacity `1`, length `1` at 80, RBX), R12 `24`
less; the leaf writes only the stack, not the values at 2944 nor the result's word at 2912. -/
theorem nxOut : srcσ wkNx.S0 σNxHd = [(150, .lit 1), (152, .var 152), (153, .lit 1),
      (154, .bin .add .W64 (.lit 18446744073709551592) (.var 154))] ∧
    srcσ wkNx.S0 σNxRes = [(150, .lit 1), (151, .var 151)] ∧
    writesWithin wkNx.S0 R.stk = true ∧ (∀ t < 8, findWrite 8 (80 + t) wkNx.S0.mem = some (.lit 1, t)) ∧
    (∀ t < 8, findWrite 8 (2912 + t) wkNx.S0.mem = none) ∧ ∀ i < 72, findWrite 8 (2944 + i) wkNx.S0.mem = none := by
  decide +kernel

/-- `λ`'s draw at `BIN.hd`: both leaves write the ground's tag `0` and keep the rest of the sponge,
and write only the stack and the sponge; the call of `duplex(2816(%rsp), ps)`. -/
theorem hdTag : (∀ j < 240, findWrite (own 0) j wkHd.S0.mem = if j < 8 then some (.lit 0, j) else none) ∧
    (∀ j < 240, findWrite (own 0) j wkHd.S1.mem = if j < 8 then some (.lit 0, j) else none) ∧
    writesWithin wkHd.S0 R.lnLim = true ∧ writesWithin wkHd.S1 R.lnLim = true ∧
    wkHd.S0.reg .rsp = some (.ptr 8 (-8)) ∧ wkHd.S0.reg .rdi = some (.ptr 8 2816) ∧
    wkHd.S0.reg .rsi = some (.var 3) := by
  decide +kernel

theorem callHdDl :
    callOk2 [] [] [] hd dl 26 wkHd.S0 R.lims [(8, 2816, 2816 + 24), (own 0, 0, 240)] [] = true := by
  decide +kernel

/-- From `BIN.dl`, the leaves write only the stack. -/
theorem stkDl : writesWithin wkDl.S0 R.stk = true ∧ writesWithin wkDl.S0 R.lnLim = true := by
  decide +kernel

/-- The edges into `BIN.lb`, from `BIN.hd` and from `BIN.dl`: the layer below's `Vec` headers. -/
theorem srcLb : srcσ wkHd.S1 belowσ = σLbS ∧ srcσ wkDl.S0 belowσ = σLbS := by
  decide +kernel

theorem callChlMl :
    callOk2 (srcσ wkChl.S0 []) [(.rax, 181)] [] chl ml 26 wkChl.S0 R.lims [] [] = true := by
  decide +kernel

/-- **The fold at 2944**: each of the nine limbs a left node's limb XOR the reduction of the
challenge times the nodes' sum, its carry-less network's terms checked against `Kernel.net`'s. -/
theorem foldChl : foldsOk wkChl.S0 = true := by
  decide +kernel

/-- `chl`'s call of `malloc(24)`: no ghost loaded, RSP below the return address, the leaf writing
only the stack. -/
theorem chlCall : srcσ wkChl.S0 [] = [] ∧ wkChl.S0.reg .rsp = some (.ptr 8 (-8)) ∧
    wkChl.S0.reg .rdi = some (.lit 24) ∧ writesWithin wkChl.S0 R.stk = true := by
  decide +kernel

theorem callMkFr :
    callOk2 (srcσ wkMk.S1 [(181, .reg .r15)]) [] [] mk fr 26 wkMk.S1 R.lims [] [] = true := by
  decide +kernel

/-- An even layer: `Q`. -/
theorem okHdQs : edgeOk2 (srcσ wkHd.S1 σQs) hd qs 25 wkHd.S1 R.lims = true := by
  decide +kernel

theorem okDlQs : edgeOk2 (srcσ wkDl.S0 σQs) dl qs 25 wkDl.S0 R.lims = true := by
  decide +kernel

end

end BIN

end ProverAsm.Bus.X64.Products
