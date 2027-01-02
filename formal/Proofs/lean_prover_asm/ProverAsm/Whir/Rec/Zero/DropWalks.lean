module

public import ProverAsm.Whir.Rec.Zero.JobWalks
public meta import ProverAsm.Whir.Rec.Zero.JobWalks
import ProverAsm.Heavy

/-!
# The walks of the frees at the end of level 0's rounds (x86-64)

From directive 2065 to 2123: the optional frees (`freesZ`), and the straight pieces between them.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

def cutsV : List Nat := [2069, 2080, 2084, 2088, 2092, 2095, 2100, 2103, 2106, 2110, 2115, 2118, 2122, 2123]

/-- **A buffer is freed** where its capacity, the word at `c`, is not 0: its address is at `p`. The test is at directive `i`, the call returns to `r`. -/
def atV (i c p r : Nat) : Cut2 where
  i := i
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw c (.var 19), fw p (.var 20), ⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ret := r

/-- The seven buffers: the test, the capacity's word, the address's word, the next directive. -/
def freesZ : List (Nat × Nat × Nat × Nat) :=
  [(2065, 960, 968, 2069), (2080, 1680, 1688, 2084), (2088, 1680, 1688, 2092), (2095, 1168, 1176, 2100), (2106, 1328, 1336, 2110), (2111, 1352, 1360, 2115), (2118, 1376, 1384, 2122)]

/-- The registers that stay over these walks, but R13. -/
def keptV : List Reg64 := [.rbx, .rbp, .r12, .r14, .r15]

/-- The tag of the stack's codeword is tested (directive 2069): EBX is it. -/
def atTagZ : Cut2 where
  i := 2069
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20)]
  words := [fw 368 (.var 21), fw 736 (.var 22), fw 1168 (.var 23), fw 1176 (.var 24), fw 1184 (.var 25)]

/-- A straight piece from directive `i`, with the words `ws`. -/
def atP (i : Nat) (ws : List Write) : Cut2 where
  i := i
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := ws

/-- The drop of the terms is called (directive 2103). -/
def atDrop : Cut2 where
  i := 2103
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 2106

/-- What each walk of `freesZ` is: the two leaves, past the call and to it. -/
def freeOkV (x : Nat × Nat × Nat × Nat) : Bool := match run code jtZ cutsV (atV x.1 x.2.1 x.2.2.1 x.2.2.2).i (atV x.1 x.2.1 x.2.2.1 x.2.2.2).S with
  | some [⟨c0, S0, t0⟩, ⟨c1, S1, t1⟩] => decide (c0 = [(.cmp .eq .W64 (.var 19) (.lit 0), true)] ∧ c1 = [(.cmp .eq .W64 (.var 19) (.lit 0), false)] ∧ t0 = .at x.2.2.2 ∧ t1 = .call "free" x.2.2.2) &&
      (writesWithin S0 [] && writesWithin S1 [(0, 0, 8)] && S0.reg .rsp == some (.ptr 0 (8 : Nat)) && S1.reg .rsp == some (.ptr 0 (0 : Nat)) && S1.reg .rdi == some (.var 20) &&
        keptV.all fun r ↦ S0.reg r == some (.reg r) && S1.reg r == some (.reg r))
  | _ => false

theorem freesZ_ok : freesZ.all freeOkV = true := by decide +kernel

sym_walk wTagZ := run code jtZ cutsV atTagZ.i atTagZ.S
sym_walk wP2084 := run code jtZ cutsV (atP 2084 []).i (atP 2084 []).S
sym_walk wP2092 := run code jtZ cutsV (atP 2092 []).i (atP 2092 []).S
sym_walk wP2100 := run code jtZ cutsV (atP 2100 []).i (atP 2100 []).S
sym_walk wP2110 := run code jtZ cutsV (atP 2110 []).i (atP 2110 []).S
sym_walk wP2115 := run code jtZ cutsV (atP 2115 [fw 544 (.var 19)]).i (atP 2115 [fw 544 (.var 19)]).S
sym_walk wP2122 := run code jtZ cutsV (atP 2122 []).i (atP 2122 []).S
sym_walk wDrop := run code jtZ cutsV atDrop.i atDrop.S

end

end ProverAsm.Whir.Rec.Zero
