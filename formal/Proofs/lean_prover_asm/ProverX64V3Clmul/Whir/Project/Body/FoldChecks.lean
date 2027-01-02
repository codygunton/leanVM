module

public import ProverX64V3Clmul.Whir.Project.Body.FoldWalks
import all ProverX64V3Clmul.Whir.Project.Body.FoldWalks
public import ProverX64V3Clmul.Whir.Project.Body.ByteForm
import ProverAsm.Heavy

/-!
# The closure of `Terms::project`: the code of a block's fold, but the bit transpose

The checks of the edges of `FoldWalks`, and what the walks write. `g…`: what a walk's run needs, for each limb.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels ProverX64V3Clmul.Whir.ChunkWalk ProverX64V3Clmul.Whir.ProjectClosure0

set_option Elab.async false

@[expose] public section

/-- Lane `j` of a vector register at a leaf. -/
def lnF (S : SState) (r : RegMm) (j : Nat) : Sym := ((S.vreg r).getD []).getD j (.lit 0)
def regsA : List RegMm := [.mm7, .mm6, .mm5, .mm4, .mm3, .mm2, .mm1, .mm0]

/-- Half `hf` of the table of output byte `b`, and the nibbles of the column's rows from byte `o` of the frame on. -/
def tabS (b hf : Nat) : List Sym := (List.range 4).map fun w ↦ .load 33 (64 * b + 32 * hf + 8 * w) 8
def colS (o w : Nat) : Sym := .loadx 0 (o + 8 * w) (.var 143) 8
def nibS' (o hf : Nat) : List Sym := (List.range 4).map fun w ↦ if hf = 0 then .bin .and .W64 (colS o w) (.lit 0x0f0f0f0f0f0f0f0f) else
  .bin .and .W64 (.bin .and .W64 (.bin .shr .W64 (colS o w) (.lit 4)) (.lit 1152657617789587455)) (.lit 0x0f0f0f0f0f0f0f0f)
/-- **Lane `w` of accumulator `b` after a turn.** -/
def accS (o b w : Nat) : Sym := xo (shufLaneSym (tabS b 1) (nibS' o 1) w) (xo (shufLaneSym (tabS b 0) (nibS' o 0) w) (.var (150 + 4 * b + w)))
def accOk (o : Nat) (S : SState) : Bool := (regsA.all fun r ↦ ((S.vreg r).getD []).length == 4) && (List.range 32).all fun j ↦ lnF S (regsA.getD (j / 4) .mm0) (j % 4) == accS o (j / 4) (j % 4)

/-- The cut without what it says of the accumulators. -/
def noAcc (c : Cut2) : Cut2 := { c with vregs := [nibV] }

def zer : List (Nat × Sym) := (List.range 32).map fun j ↦ (150 + j, .lit 0)
def inc (j n : Nat) : Nat × Sym := (j, .bin .add .W64 (.var j) (.lit n))
def m480 : Sym := .bin .add .W64 (.var 146) (.lit 18446744073709551136)
def f3738 : List (Nat × Sym) := [(143, .lit 0), (148, .var 146), (149, m480)] ++ zer
def f3750 : List (Nat × Sym) := [inc 143 64, inc 148 1536, inc 149 1536]
def f3807 : List (Nat × Sym) := [(143, .lit 0), (144, .lit 0), (149, m480)] ++ zer
def f3857 : List (Nat × Sym) := [inc 143 64, inc 144 1536, inc 149 1536]
def f3914 : List (Nat × Sym) := [inc 146 512]
def f3733 : List (Nat × Sym) := [(146, .bin .add .W64 (.var 57) (.lit 480))]

/-- **The rows of a half of the accumulators**, put together to words: byte `b` of row `R`'s word is byte `R % 8` of lane `R / 8` of accumulator `b`. -/
def rowsOk (o : Nat) (S : SState) : Bool := wal S 0 && (List.range 32).all fun R ↦ wok S 0 (o + 8 * R) &&
  (List.range 8).all fun b ↦ match byB (wat S 0 (o + 8 * R)) b with
    | some (.var v, j) => Nat.beq v (150 + 4 * b + R / 8) && Nat.beq j (R % 8)
    | _ => false

/-- The turns' conditions. -/
abbrev ct : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 64) (.var 143)) (.lit 8192))
abbrev cu : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 1536) (.var 144)) (.lit 196608))

end

public section

theorem g3644 : callC 11984 [] [] (c3644 127) c3718 F3644.S0 [] [(0, 2200, 3736)] = true ∧ turn 127 F3644.S0 = true ∧ F3644.S0.reg .rsp = some (.ptr 0 0) ∧ F3644.S0.reg .rdi = some (.ptr 0 2200) ∧
    F3644.S0.reg .rsi = some (.lit 0) ∧ F3644.S0.reg .rdx = some (.lit 1536) ∧ writesWithin F3644.S0 [(0, 0, 504 + 8), (0, 11872, 11936)] = true := by decide +kernel
theorem g3718 : callC 11984 [] [] c3718 c3733 F3718.S0 [] [(0, 664, 2200)] = true ∧ F3718.S0.reg .rsp = some (.ptr 0 0) ∧ F3718.S0.reg .rdi = some (.ptr 0 664) ∧
    F3718.S0.reg .rsi = some (.lit 0) ∧ F3718.S0.reg .rdx = some (.lit 1536) ∧ writesWithin F3718.S0 [(0, 0, 512)] = true := by decide +kernel
theorem g3733 : edgeC 11984 f3733 c3733 (c3738 0) F3733.S0 = true ∧ writesWithin F3733.S0 [] = true := by decide +kernel
theorem g3958 : callC 11984 [] [] c3958 c3991 F3958.S0 [] [(0, 664, 2200)] = true ∧ F3958.S0.reg .rsp = some (.ptr 0 0) ∧ F3958.S0.reg .rdi = some (.ptr 0 664) ∧
    F3958.S0.reg .rsi = some (.ptr 0 2200) ∧ F3958.S0.reg .rdx = some (.lit 1536) ∧ writesWithin F3958.S0 [(0, 0, 8), (0, 2200, 3736)] = true ∧ wal F3958.S0 0 = true ∧
    ∀ i < 64, ∀ l < 3, wok F3958.S0 0 (2200 + 24 * i + 8 * l) = true ∧ unjD (wat F3958.S0 0 (2200 + 24 * i + 8 * l)) = .load 0 (664 + 512 * l + 8 * i) 8 := by decide +kernel
theorem g3991 : callC 11984 [] [] c3991 c3997 F3991.S0 [(33, 0, 8)] [] = true ∧ F3991.S0.reg .rsp = some (.ptr 0 0) ∧ F3991.S0.reg .rdi = some (.bin .add .W64 (.lit 8) (.var 73)) ∧
    F3991.S0.reg .rsi = some (.ptr 0 664) ∧ F3991.S0.reg .rdx = some (.lit 1536) ∧ writesWithin F3991.S0 [(0, 0, 8), (33, 0, 8)] = true ∧ wal F3991.S0 33 = true ∧ wok F3991.S0 33 0 = true ∧
    wat F3991.S0 33 0 = .lit 1 := by decide +kernel
theorem g3997 : edgeC 11984 [] c3997 c3554 F3997.S0 = true := by decide +kernel

theorem g3738 : ∀ kk < 3, ∃ S, run code jl cutsY (c3738 kk).i (c3738 kk).S = some [⟨[], S, .at 3750⟩] ∧ edgeC 11984 f3738 (c3738 kk) (c3750 kk) S = true ∧ writesWithin S [] = true := by
  intro kk hk
  rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl
  · exact ⟨F3738_0.S0, F3738_0, by decide +kernel⟩
  · exact ⟨F3738_1.S0, F3738_1, by decide +kernel⟩
  · exact ⟨F3738_2.S0, F3738_2, by decide +kernel⟩
set_option maxHeartbeats 1600000 in
theorem g3750 : ∀ kk < 3, ∃ S, run code jl cutsY (c3750 kk).i (withB (c3750 kk) nibB) = some [⟨[(ct, true)], S, .at 3750⟩, ⟨[(ct, false)], S, .at 3807⟩] ∧ edgeC 11984 f3750 (c3750 kk) (noAcc (c3750 kk)) S = true ∧
    edgeC 11984 [] (c3750 kk) (noAcc (c3807 kk)) S = true ∧ accOk 3744 S = true ∧ writesWithin S [] = true := by
  intro kk hk
  rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl
  · exact ⟨F3750_0.S0, F3750_0, by decide +kernel⟩
  · exact ⟨F3750_1.S0, F3750_1, by decide +kernel⟩
  · exact ⟨F3750_2.S0, F3750_2, by decide +kernel⟩
theorem g3807 : ∀ kk < 3, ∃ S, run code jl cutsY (c3807 kk).i (c3807 kk).S = some [⟨[], S, .at 3857⟩] ∧ edgeC 11984 f3807 (c3807 kk) (c3857 kk) S = true ∧ rowsOk (664 + 512 * kk) S = true ∧
    writesWithin S [(0, 664 + 512 * kk, 920 + 512 * kk)] = true := by
  intro kk hk
  rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl
  · exact ⟨F3807_0.S0, F3807_0, by decide +kernel⟩
  · exact ⟨F3807_1.S0, F3807_1, by decide +kernel⟩
  · exact ⟨F3807_2.S0, F3807_2, by decide +kernel⟩
set_option maxHeartbeats 1600000 in
theorem g3857 : ∀ kk < 3, ∃ S, run code jl cutsY (c3857 kk).i (withB (c3857 kk) nibB) = some [⟨[(cu, true)], S, .at 3857⟩, ⟨[(cu, false)], S, .at 3914⟩] ∧ edgeC 11984 f3857 (c3857 kk) (noAcc (c3857 kk)) S = true ∧
    edgeC 11984 [] (c3857 kk) (noAcc (c3914 kk)) S = true ∧ accOk 3776 S = true ∧ writesWithin S [] = true := by
  intro kk hk
  rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl
  · exact ⟨F3857_0.S0, F3857_0, by decide +kernel⟩
  · exact ⟨F3857_1.S0, F3857_1, by decide +kernel⟩
  · exact ⟨F3857_2.S0, F3857_2, by decide +kernel⟩
theorem g3914 : ∀ kk < 2, ∃ S, run code jl cutsY (c3914 kk).i (c3914 kk).S = some [⟨[], S, .at 3738⟩] ∧ edgeC 11984 f3914 (c3914 kk) (c3738 (kk + 1)) S = true ∧ rowsOk (920 + 512 * kk) S = true ∧
    writesWithin S [(0, 920 + 512 * kk, 1176 + 512 * kk)] = true := by
  intro kk hk
  rcases (by omega : kk = 0 ∨ kk = 1) with rfl | rfl
  · exact ⟨F3914_0.S0, F3914_0, by decide +kernel⟩
  · exact ⟨F3914_1.S0, F3914_1, by decide +kernel⟩
theorem g3914e : edgeC 11984 [] (c3914 2) c3958 F3914_2.S0 = true ∧ rowsOk 1944 F3914_2.S0 = true ∧ writesWithin F3914_2.S0 [(0, 1944, 2200)] = true := by decide +kernel

/-- **The accumulators' ghosts** are in no cut that does not speak of them. -/
theorem free_acc : ∀ kk < 3, ∀ i < 32, [noAcc (c3750 kk), noAcc (c3807 kk), noAcc (c3857 kk), noAcc (c3914 kk)].all (fun c ↦ stFree (some (150 + i)) c.S && c.rs.all fun p ↦ p.1 != 150 + i) = true := by decide +kernel

end

end ProverX64V3Clmul.Whir.Project.Body
