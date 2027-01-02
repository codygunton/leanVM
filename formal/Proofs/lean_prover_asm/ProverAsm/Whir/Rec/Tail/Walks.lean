module

public import ProverAsm.Whir.Rec.Weights.FoldWalks
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The last level's sumcheck: the walks (x86-64)

After its openings (directive 7730) the last level runs a sumcheck of all variables that are left. R14 counts the rounds left (loop `_1347`, 7954). In a round the code sends the message and draws the challenge
(7978), then folds the polynomial (R12) and the weight (RBX): by `fold_and_msg_lsb` where more than two scalars are left, else with two blocks of one scalar that it computes itself (8021 to 8161). Both ways
meet at 8168. The template of 8187 is the first free after the loop.
-/

namespace ProverAsm.Whir.Rec.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jt : List (Nat × Nat) := [(7737, 9061), (7748, 7944), (7754, 8187), (7980, 7987), (7986, 7991), (7993, 8021), (8016, 8168), (8020, 8168), (8030, 8868), (8033, 9363), (8035, 9358), (8099, 8873),
  (8101, 9372), (8103, 9369), (8159, 8162), (8170, 8174), (8184, 7954), (8186, 9437), (8190, 9428), (8192, 8195)]

def cuts : List Nat := [7954, 7991, 8021, 8094, 8158, 8162, 8168, 8174, 8187, 8195, 9061, 9358, 9363, 9369, 9372, 9428, 9437]

/-- The openings are done (directive 7730): the folded polynomial's `Vec` at 496, the weight's address and capacity, its number of scalars. -/
def atA : Cut2 where
  i := 7730
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 496 (.var 19), fw 504 (.var 20), fw 512 (.var 21), fw 464 (.var 22), fw 184 (.var 23), fw 88 (.var 24)]
  ret := 7746

/-- `round_msg_lsb` returned (directive 7746). -/
def atB : Cut2 where
  i := 7746
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 19)]
  words := [fw 464 (.var 20), fw 184 (.var 21)]

/-- A round starts (directive 7954): its message at 1168. -/
def atC : Cut2 where
  i := 7954
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 1168 (.var 19), fw 1176 (.var 20), fw 1184 (.var 21), fw 1192 (.var 22), fw 1200 (.var 23), fw 1208 (.var 24), fw 7824 (.var 25)]
  bounds := [alignFactAt 0 3144 16]
  ret := 7975

/-- The first scalar is sent (directive 7975). -/
def atD : Cut2 where
  i := 7975
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 19), (.rbp, .ptr 0 3192)]
  words := []
  ret := 7978

/-- Both scalars are sent (directive 7978): R13 is the `ProverState`, region 1, where no challenge waits. -/
def atE : Cut2 where
  i := 7978
  rs := [(17, 7832), (18, 288)]
  regs := [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]
  words := [⟨1, 0, 8, .lit 0⟩]
  ret := 7991

/-- The challenge is drawn (directive 7991). -/
def atF : Cut2 where
  i := 7991
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 19), (.r15, .var 20), (.rbx, .var 21)]
  words := [fw 88 (.var 22)]
  ret := 8001

/-- `fold_and_msg_lsb` returned (directive 8001): the two new `Vec`s and the next message at 3136; region 1 is the slot of `free`. -/
def atG : Cut2 where
  i := 8001
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 19)]
  words := [fw 3136 (.var 20), fw 3144 (.var 21), fw 3152 (.var 22), fw 3160 (.var 23), fw 3168 (.var 24), fw 3176 (.var 25), fw 3184 (.var 26), fw 3192 (.var 27), fw 3200 (.var 28), fw 3208 (.var 29),
    fw 3216 (.var 30), fw 3224 (.var 31), fw 16 (.var 32), ⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ret := 8020

/-- A place from which the code only goes on (directives 8020, 8162, 8174). -/
def atN (i ret : Nat) : Cut2 where
  i := i
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := ret

/-- The old polynomial is freed, the new ones are there (directive 8168): RBX is the old weight, its capacity at 8. -/
def atH : Cut2 where
  i := 8168
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 19)]
  words := [fw 8 (.var 20), ⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ret := 8174

/-- The span is dropped (directive 8178): R13, RBP the new weight and its capacity, the new polynomial at 96, its capacity at 48, R14 the rounds left with this one, R15 the scalars left. -/
def atJ : Cut2 where
  i := 8178
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 19), (.rbp, .var 20), (.r14, .var 21), (.r15, .var 22)]
  words := [fw 96 (.var 23), fw 48 (.var 24)]

/-- No round is left (directive 8187). -/
def atK : Cut2 where
  i := 8187
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.r13, .var 19), (.rbp, .var 20)]
  words := [fw 88 (.var 21), ⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ret := 8195

/-- Two scalars are left (directive 8021): the challenge at 288; region 1 is the slot of `malloc`. -/
def atL : Cut2 where
  i := 8021
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨1, 0, 8, .label "malloc"⟩]
  labels := [("malloc@GOTPCREL", 1)]
  bounds := [alignFactAt 0 296 16, alignFactAt 0 56 16, alignFactAt 0 104 16]
  ret := 8029

/-- `malloc` refused the block of a scalar (directive 8029 or 8096). -/
def atZ (i ret : Nat) : Cut2 where
  i := i
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .lit 0)]
  words := []
  ret := ret

/-- `malloc` gave the block of the polynomial's scalar (directive 8029), region 3; the two scalars in region 2, the shuffle's table in region 1. -/
def atM : Cut2 where
  i := 8029
  rs := [(17, 7832), (18, 16), (19, 48), (20, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 22), (.r12, .ptr 2 0), (.r15, .lit 2)]
  words := []
  labels := [(".LCPI660_0", 1)]
  bounds := [alignFactAt 1 0 16, alignFactAt 0 56 16, alignFactAt 0 104 16, alignFactAt 0 232 16, alignFactAt 0 568 16]
  aliases := [(.var 22, 3, 0)]

/-- `malloc` gave the block of the weight's scalar (directive 8096), region 3; the weight's two in region 2. -/
def atO : Cut2 where
  i := 8096
  rs := [(17, 7832), (18, 16), (19, 48), (20, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 22), (.rbx, .ptr 2 0), (.rbp, .var 23)]
  words := [fw 88 (.lit 2)]
  labels := [(".LCPI660_0", 1)]
  bounds := [alignFactAt 1 0 16, alignFactAt 0 56 16, alignFactAt 0 232 16, alignFactAt 0 568 16]
  aliases := [(.var 22, 3, 0)]

/-- The polynomial's scalar is stored (directive 8094): the second call of `malloc`. -/
def atM2 : Cut2 where
  i := 8094
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨1, 0, 8, .label "malloc"⟩]
  labels := [("malloc@GOTPCREL", 1)]
  ret := 8096

/-- The weight's scalar is stored (directive 8158): the old polynomial is freed. -/
def atO2 : Cut2 where
  i := 8158
  rs := [(17, 7832), (18, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 19)]
  words := [fw 16 (.var 20), ⟨1, 0, 8, .label "free"⟩]
  labels := [("free@GOTPCREL", 1)]
  ret := 8162

sym_walk wA := run code jt cuts atA.i atA.S
sym_walk wB := run code jt cuts atB.i atB.S
sym_walk wC := run code jt (cuts.erase 7954) atC.i atC.S
sym_walk wD := run code jt cuts atD.i atD.S
sym_walk wE := run code jt cuts atE.i atE.S
sym_walk wF := run code jt (cuts.erase 7991) atF.i atF.S
sym_walk wG := run code jt cuts atG.i atG.S
sym_walk wG2 := run code jt cuts (atN 8020 0).i (atN 8020 0).S
sym_walk wH := run code jt (cuts.erase 8168) atH.i atH.S
sym_walk wI := run code jt (cuts.erase 8174) (atN 8174 8178).i (atN 8174 8178).S
sym_walk wJ := run code jt cuts atJ.i atJ.S
sym_walk wK := run code jt (cuts.erase 8187) atK.i atK.S
sym_walk wL := run code jt (cuts.erase 8021) atL.i atL.S
sym_walk wZ1 := run code jt cuts (atZ 8029 8872).i (atZ 8029 8872).S
sym_walk wZ2 := run code jt cuts (atZ 8096 8877).i (atZ 8096 8877).S
sym_walk wM := run code jt (8868 :: cuts) atM.i atM.S
sym_walk wO := run code jt (8873 :: cuts) atO.i atO.S
sym_walk wM2 := run code jt (cuts.erase 8094) atM2.i atM2.S
sym_walk wO2 := run code jt (cuts.erase 8158) atO2.i atO2.S
sym_walk wP := run code jt (cuts.erase 8162) (atN 8162 0).i (atN 8162 0).S

end

end ProverAsm.Whir.Rec.Tail
