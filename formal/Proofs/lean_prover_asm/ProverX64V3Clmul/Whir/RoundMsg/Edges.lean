module

public import ProverX64V3Clmul.Whir.RoundMsg.Walks
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Stage
import all ProverX64V3Clmul.Whir.RoundMsg.Walks

/-!
# `round_msg_lsb`'s claim closure: the edges between its cuts (x86-64)

`g…` is the next cut's ghosts and `k…` the check of the edge; `r…` the check of a call of `adjacent_dots`, whose output is at the offset `160` or `256` of the frame.
-/

namespace ProverX64V3Clmul.Whir.RoundMsg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.RowsSums (edgeC mkσG)

set_option Elab.async false

public section

@[expose] section

noncomputable def g46 : List (Nat × Sym) := mkσG 50 c46 w14.S2
noncomputable def g80 : List (Nat × Sym) := mkσG 50 c80 w14.S2
noncomputable def g69_126 : List (Nat × Sym) := mkσG 50 c126 w69.S0
noncomputable def g69_167 : List (Nat × Sym) := mkσG 50 c167 w69.S1
noncomputable def g101_167 : List (Nat × Sym) := mkσG 50 c167 w101.S0
noncomputable def g101_126 : List (Nat × Sym) := mkσG 50 c126 w101.S1
noncomputable def g151_126 : List (Nat × Sym) := mkσG 50 c126 w151.S0
noncomputable def g151_167 : List (Nat × Sym) := mkσG 50 c167 w151.S1

/-- A call's results: the output's words at the offset `o` of the frame. -/
def resW (o : Nat) : List (Nat × Nat × Nat) := (List.range 12).map fun i ↦ (0, o + 8 * i, 80 + i)

def outL (o : Nat) : List (Nat × Nat × Nat) := [(0, o, o + 96)]

/-- The ghosts that the call at the later tasks gives: the next task's first element. -/
noncomputable def g151 : List (Nat × Sym) := [(57, (w126.S3.reg .r12).getD (.lit 0))]

end

theorem k46 : edgeC g46 c14 c46 8 w14.S2 dirtyS dirtyF [] = true := by decide +kernel
theorem k80 : edgeC g80 c14 c80 8 w14.S2 dirtyS dirtyF [] = true := by decide +kernel
theorem k69_126 : edgeC g69_126 c69 c126 8 w69.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k69_167 : edgeC g69_167 c69 c167 8 w69.S1 dirtyF dirtyF c167.aliases = true := by decide +kernel
theorem k101_167 : edgeC g101_167 c101 c167 8 w101.S0 dirtyF dirtyF c167.aliases = true := by decide +kernel
theorem k101_126 : edgeC g101_126 c101 c126 8 w101.S1 dirtyF dirtyF [] = true := by decide +kernel
theorem k151_126 : edgeC g151_126 c151 c126 8 w151.S0 dirtyF dirtyF [] = true := by decide +kernel
theorem k151_167 : edgeC g151_167 c151 c167 8 w151.S1 dirtyF dirtyF c167.aliases = true := by decide +kernel
theorem r69 : callOk2 [] [] (resW 160) c46 c69 8 w46.S3 dirtyF (outL 160) [] = true := by decide +kernel
theorem r101 : callOk2 [] [] (resW 256) c80 c101 8 w80.S3 dirtyF (outL 256) [] = true := by decide +kernel
theorem r151 : callOk2 g151 [] (resW 160) c126 c151 8 w126.S3 dirtyF (outL 160) [] = true := by decide +kernel
theorem kX : exitOk fsz c167.toCut w167.S0 (.var 16) dirtyS = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.RoundMsg
