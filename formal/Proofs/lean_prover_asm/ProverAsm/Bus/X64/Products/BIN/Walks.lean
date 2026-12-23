module

public import ProverAsm.Bus.X64.Products.R.Walks
public import ProverAsm.Bus.X64.Products.Q.Cuts
public meta import ProverAsm.Bus.X64.Products.R.Walks
public meta import ProverAsm.Bus.X64.Products.Q.Cuts

/-!
# `gkr::prove_products_with`: `BIN`'s walks and their edges

A walk from each cut of `BIN` (`BIN.stops`), and each leaf at a cut checked: the edges (`edgeOk2`)
under the ghosts the leaf gives the next cut (`srcσ`), the calls of `duplex` (`λ`, the six pushes'
and the challenge's, its 24 bytes at 672 the challenge's ghosts 178 to 180), of
`do_reserve_and_handle`, of `malloc(24)` (RAX the new point's block, ghost 181) and of `free`. An even layer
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
abbrev P (j : Nat) : Push := pushes.getD j ⟨0, 0, 0, 0, 0⟩

/-- A word of the local area at `o` as ghost `g`, for each `(g, o)`. -/
def words (l : List (Nat × Nat)) : List (Nat × Src) := l.map fun q => (q.1, .word q.2)

/-- The count of the scalars waiting (`232(ps)`). -/
def cntσ : List (Nat × Src) := [(144, .lit (R.ldp 232))]

/-- A push's head: the proof's length (`256(ps)`) and its end. -/
def hdσ : List (Nat × Src) := (R.pushσ 146).map fun q => (q.1, .lit q.2)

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

def σT2Ln0 : List (Nat × Src) := cntσ ++ wT2σ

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
sym_walk wkDx0 := run code jumpTargets BIN.stops (P 0).dxC.i (P 0).dxC.S
sym_walk wkLn0 := run code jumpTargets BIN.stops (P 0).lnC.i (P 0).lnC.S
sym_walk wkRv0 := run code jumpTargets BIN.stops (P 0).rvC.i (P 0).rvC.S
sym_walk wkPh0 := run code jumpTargets BIN.stops (P 0).hdC.i (P 0).hdC.S
sym_walk wkDx1 := run code jumpTargets BIN.stops (P 1).dxC.i (P 1).dxC.S
sym_walk wkLn1 := run code jumpTargets BIN.stops (P 1).lnC.i (P 1).lnC.S
sym_walk wkRv1 := run code jumpTargets BIN.stops (P 1).rvC.i (P 1).rvC.S
sym_walk wkPh1 := run code jumpTargets BIN.stops (P 1).hdC.i (P 1).hdC.S
sym_walk wkDx2 := run code jumpTargets BIN.stops (P 2).dxC.i (P 2).dxC.S
sym_walk wkLn2 := run code jumpTargets BIN.stops (P 2).lnC.i (P 2).lnC.S
sym_walk wkRv2 := run code jumpTargets BIN.stops (P 2).rvC.i (P 2).rvC.S
sym_walk wkPh2 := run code jumpTargets BIN.stops (P 2).hdC.i (P 2).hdC.S
sym_walk wkDx3 := run code jumpTargets BIN.stops (P 3).dxC.i (P 3).dxC.S
sym_walk wkLn3 := run code jumpTargets BIN.stops (P 3).lnC.i (P 3).lnC.S
sym_walk wkRv3 := run code jumpTargets BIN.stops (P 3).rvC.i (P 3).rvC.S
sym_walk wkPh3 := run code jumpTargets BIN.stops (P 3).hdC.i (P 3).hdC.S
sym_walk wkDx4 := run code jumpTargets BIN.stops (P 4).dxC.i (P 4).dxC.S
sym_walk wkLn4 := run code jumpTargets BIN.stops (P 4).lnC.i (P 4).lnC.S
sym_walk wkRv4 := run code jumpTargets BIN.stops (P 4).rvC.i (P 4).rvC.S
sym_walk wkPh4 := run code jumpTargets BIN.stops (P 4).hdC.i (P 4).hdC.S
sym_walk wkDx5 := run code jumpTargets BIN.stops (P 5).dxC.i (P 5).dxC.S
sym_walk wkLn5 := run code jumpTargets BIN.stops (P 5).lnC.i (P 5).lnC.S
sym_walk wkRv5 := run code jumpTargets BIN.stops (P 5).rvC.i (P 5).rvC.S
sym_walk wkPh5 := run code jumpTargets BIN.stops (P 5).hdC.i (P 5).hdC.S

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

theorem okT2Ln0 : edgeOk2 (srcσ wkT2.S1 σT2Ln0) t2 (P 0).lnC 26 wkT2.S1 R.lims = true := by
  decide +kernel

theorem okDx0Ln0 : edgeOk2 (srcσ wkDx0.S0 cntσ) (P 0).dxC (P 0).lnC 26 wkDx0.S0 R.lims = true := by
  decide +kernel

theorem okLn0Hd0 : edgeOk2 (srcσ wkLn0.S2 hdσ) (P 0).lnC (P 0).hdC 26 wkLn0.S2 R.lims = true := by
  decide +kernel

theorem okRv0Hd0 : edgeOk2 (srcσ wkRv0.S0 hdσ) (P 0).rvC (P 0).hdC 26 wkRv0.S0 R.lims = true := by
  decide +kernel

theorem okDx1Ln1 : edgeOk2 (srcσ wkDx1.S0 cntσ) (P 1).dxC (P 1).lnC 26 wkDx1.S0 R.lims = true := by
  decide +kernel

theorem okLn1Hd1 : edgeOk2 (srcσ wkLn1.S2 hdσ) (P 1).lnC (P 1).hdC 26 wkLn1.S2 R.lims = true := by
  decide +kernel

theorem okRv1Hd1 : edgeOk2 (srcσ wkRv1.S0 hdσ) (P 1).rvC (P 1).hdC 26 wkRv1.S0 R.lims = true := by
  decide +kernel

theorem okDx2Ln2 : edgeOk2 (srcσ wkDx2.S0 cntσ) (P 2).dxC (P 2).lnC 26 wkDx2.S0 R.lims = true := by
  decide +kernel

theorem okLn2Hd2 : edgeOk2 (srcσ wkLn2.S2 hdσ) (P 2).lnC (P 2).hdC 26 wkLn2.S2 R.lims = true := by
  decide +kernel

theorem okRv2Hd2 : edgeOk2 (srcσ wkRv2.S0 hdσ) (P 2).rvC (P 2).hdC 26 wkRv2.S0 R.lims = true := by
  decide +kernel

theorem okDx3Ln3 : edgeOk2 (srcσ wkDx3.S0 cntσ) (P 3).dxC (P 3).lnC 26 wkDx3.S0 R.lims = true := by
  decide +kernel

theorem okLn3Hd3 : edgeOk2 (srcσ wkLn3.S2 hdσ) (P 3).lnC (P 3).hdC 26 wkLn3.S2 R.lims = true := by
  decide +kernel

theorem okRv3Hd3 : edgeOk2 (srcσ wkRv3.S0 hdσ) (P 3).rvC (P 3).hdC 26 wkRv3.S0 R.lims = true := by
  decide +kernel

theorem okDx4Ln4 : edgeOk2 (srcσ wkDx4.S0 cntσ) (P 4).dxC (P 4).lnC 26 wkDx4.S0 R.lims = true := by
  decide +kernel

theorem okLn4Hd4 : edgeOk2 (srcσ wkLn4.S2 hdσ) (P 4).lnC (P 4).hdC 26 wkLn4.S2 R.lims = true := by
  decide +kernel

theorem okRv4Hd4 : edgeOk2 (srcσ wkRv4.S0 hdσ) (P 4).rvC (P 4).hdC 26 wkRv4.S0 R.lims = true := by
  decide +kernel

theorem okDx5Ln5 : edgeOk2 (srcσ wkDx5.S0 cntσ) (P 5).dxC (P 5).lnC 26 wkDx5.S0 R.lims = true := by
  decide +kernel

theorem okLn5Hd5 : edgeOk2 (srcσ wkLn5.S2 hdσ) (P 5).lnC (P 5).hdC 26 wkLn5.S2 R.lims = true := by
  decide +kernel

theorem okRv5Hd5 : edgeOk2 (srcσ wkRv5.S0 hdσ) (P 5).rvC (P 5).hdC 26 wkRv5.S0 R.lims = true := by
  decide +kernel

theorem okHd0Ln1 : edgeOk2 (srcσ wkPh0.S1 cntσ) (P 0).hdC (P 1).lnC 26 wkPh0.S1 R.lims = true := by
  decide +kernel

theorem okHd1Ln2 : edgeOk2 (srcσ wkPh1.S1 cntσ) (P 1).hdC (P 2).lnC 26 wkPh1.S1 R.lims = true := by
  decide +kernel

theorem okHd2Ln3 : edgeOk2 (srcσ wkPh2.S1 cntσ) (P 2).hdC (P 3).lnC 26 wkPh2.S1 R.lims = true := by
  decide +kernel

theorem okHd3Ln4 : edgeOk2 (srcσ wkPh3.S1 cntσ) (P 3).hdC (P 4).lnC 26 wkPh3.S1 R.lims = true := by
  decide +kernel

theorem okHd4Ln5 : edgeOk2 (srcσ wkPh4.S1 cntσ) (P 4).hdC (P 5).lnC 26 wkPh4.S1 R.lims = true := by
  decide +kernel

theorem okHd5Chl : edgeOk2 (srcσ wkPh5.S1 σChl) (P 5).hdC chl 26 wkPh5.S1 R.lims = true := by
  decide +kernel

theorem okMlMk : edgeOk2 (srcσ wkMl.S1 []) ml mk 26 wkMl.S1 R.lims = true := by
  decide +kernel

theorem okMkNx : edgeOk2 (srcσ wkMk.S0 σNx) mk nx 26 wkMk.S0 R.lims = true := by
  decide +kernel

theorem okFrNx : edgeOk2 (srcσ wkFr.S0 σNx) fr nx 26 wkFr.S0 R.lims = true := by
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

theorem callT2Dx0 :
    callOk2 (srcσ wkT2.S2 wT2σ) [] [] t2 (P 0).dxC 26 wkT2.S2 R.lims R.duplexLim [] = true := by
  decide +kernel

theorem callLn0Rv0 :
    callOk2 (srcσ wkLn0.S1 []) [] [] (P 0).lnC (P 0).rvC 26 wkLn0.S1 R.lims R.reserveLim [] = true := by
  decide +kernel

theorem callLn1Rv1 :
    callOk2 (srcσ wkLn1.S1 []) [] [] (P 1).lnC (P 1).rvC 26 wkLn1.S1 R.lims R.reserveLim [] = true := by
  decide +kernel

theorem callLn2Rv2 :
    callOk2 (srcσ wkLn2.S1 []) [] [] (P 2).lnC (P 2).rvC 26 wkLn2.S1 R.lims R.reserveLim [] = true := by
  decide +kernel

theorem callLn3Rv3 :
    callOk2 (srcσ wkLn3.S1 []) [] [] (P 3).lnC (P 3).rvC 26 wkLn3.S1 R.lims R.reserveLim [] = true := by
  decide +kernel

theorem callLn4Rv4 :
    callOk2 (srcσ wkLn4.S1 []) [] [] (P 4).lnC (P 4).rvC 26 wkLn4.S1 R.lims R.reserveLim [] = true := by
  decide +kernel

theorem callLn5Rv5 :
    callOk2 (srcσ wkLn5.S1 []) [] [] (P 5).lnC (P 5).rvC 26 wkLn5.S1 R.lims R.reserveLim [] = true := by
  decide +kernel

theorem callHd0Dx1 :
    callOk2 (srcσ wkPh0.S2 []) [] [] (P 0).hdC (P 1).dxC 26 wkPh0.S2 R.lims R.duplexLim [] = true := by
  decide +kernel

theorem callHd1Dx2 :
    callOk2 (srcσ wkPh1.S2 []) [] [] (P 1).hdC (P 2).dxC 26 wkPh1.S2 R.lims R.duplexLim [] = true := by
  decide +kernel

theorem callHd2Dx3 :
    callOk2 (srcσ wkPh2.S2 []) [] [] (P 2).hdC (P 3).dxC 26 wkPh2.S2 R.lims R.duplexLim [] = true := by
  decide +kernel

theorem callHd3Dx4 :
    callOk2 (srcσ wkPh3.S2 []) [] [] (P 3).hdC (P 4).dxC 26 wkPh3.S2 R.lims R.duplexLim [] = true := by
  decide +kernel

theorem callHd4Dx5 :
    callOk2 (srcσ wkPh4.S2 []) [] [] (P 4).hdC (P 5).dxC 26 wkPh4.S2 R.lims R.duplexLim [] = true := by
  decide +kernel

theorem callHd5Chl :
    callOk2 (srcσ wkPh5.S0 []) [] chlM (P 5).hdC chl 26 wkPh5.S0 R.lims R.duplexLim [] = true := by
  decide +kernel

theorem callChlMl :
    callOk2 (srcσ wkChl.S0 []) [(.rax, 181)] [] chl ml 26 wkChl.S0 R.lims [] [] = true := by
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
