import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Copy
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: the reads copied by vector instructions (x86-64)

- `zx_step`: `vpmovzxdq` from memory, for which the symbolic executor has no rule: four `u32` in the lanes of a register;
- `Now.copy16`, `Now.copy4`: the loops that copy 16 reads and four reads at a time (402 to 414, 424 to 430);
- `Now.reads`: all the reads (297 to 352).
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Blk Within within_add and_self_eq0 loadW apart_of_off)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call entryFrame)
open Kraken.X64

/-! ## `vpmovzxdq` -/

theorem wordOf_add' (d : DataMem) (a : BitVec 64) (n n' : Nat) : wordOf d a (n + n') = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) n' := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.pow_add]
  ring

theorem digit_mid {L M H p q : Nat} (hp : L < p) (hq : M < q) : (L + p * (M + q * H)) / p % q = M := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hp, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

/-- `u32` number `j` of 16 bytes. -/
theorem dword_of (d : DataMem) (a : BitVec 64) {j : Nat} (hj : j < 4) : wordOf d a 16 / 256 ^ (4 * j) % 256 ^ 4 = wordOf d (a + BitVec.ofNat 64 (4 * j)) 4 := by
  have h1 := wordOf_add' d a (4 * j) (4 + (12 - 4 * j))
  rw [wordOf_add' d (a + BitVec.ofNat 64 (4 * j)) 4 (12 - 4 * j), show 4 * j + (4 + (12 - 4 * j)) = 16 by omega] at h1
  rw [h1]
  exact digit_mid (wordOf_lt_pow d a (4 * j)) (wordOf_lt_pow d _ 4)

/-- **`vpmovzxdq` from memory** at directive `i`: the four `u32` at `A` in the register `r`. -/
theorem zx_step [Host] {k : Nat} (hp : Placed ec k) {i : Nat} {r : RegMm} {sw : AvxWidth} {a : AddrExpr} (hc : ec[i]? = some (.instr (.avx .W64 .W256 (.vpmovzx .W32 .W64 (.ymm r) (.mem (w := sw) a))))) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) {A : BitVec 64}
    (hseg : a.seg = none) (hA : ∀ p, (a.interp (address_size := ⟨.W64⟩) st.data.regs p).zeroExtend 64 = A) (hmap : Mapped st.data.dmem A 16) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + (i + 1)) ∧ st'.data.regs = st.data.regs ∧ st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df ∧ (∀ r', r ≠ r' → st'.data.zmms.get512 r' = st.data.zmms.get512 r') ∧
      ∀ j < 4, lane64 (st'.data.zmms.get512 r) j = BitVec.ofNat 64 (wordOf st.data.dmem (A + BitVec.ofNat 64 (4 * j)) 4)) st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.step1 (Host.eventually_of_interpE (env := Env.ofMachine m [(A, 16)]) (Cfg.placed_infix hp hc) ?_)
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpLowBytes, MachineData.linear, MachineData.linearAt, hseg]
  rw [hA]
  refine Kraken.Effects.AllAcc.read (fun j hj ↦ ⟨0, A, 16, rfl, j, hj, rfl⟩) ?_
  have hl : Mem.loadInt m.dmem A (AvxWidth.W256.bits / Width.W64.bits * Width.W32.bytes) = some ((wordOf m.dmem A 16 : Nat) : Int) := by
    show Mem.loadInt m.dmem A 16 = _
    rw [loadInt_of_get? m.dmem A 16 (fun i ↦ (m.dmem.get? (A + BitVec.ofNat 64 i)).getD 0) fun i hi ↦ ?_, ofBytes_natCast, LibcWitness.wordOf_eq_ofBytes]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    dsimp only at hb
    rw [hb, Option.getD_some]
  rw [hl]
  have hz : ∀ r', ((m.setAvxReg (w := .W256) (.ymm r) (BitVec.extendLanes Width.W32 Width.W64 false (BitVec.ofInt (8 * (AvxWidth.W256.bits / Width.W64.bits * Width.W32.bytes)) (wordOf m.dmem A 16 : Int)))).zmms.get512 r') =
      if r = r' then (BitVec.extendLanes (simdW := .W256) Width.W32 Width.W64 false (BitVec.ofInt (8 * (AvxWidth.W256.bits / Width.W64.bits * Width.W32.bytes)) (wordOf m.dmem A 16 : Int))).zeroExtend 512 else m.zmms.get512 r' := fun r' ↦ get512_set512 m.zmms r r' _
  refine ⟨by rw [Nat.add_assoc], rfl, rfl, rfl, fun r' hr ↦ (hz r').trans (ite_eq_right hr), fun j hj ↦ ?_⟩
  dsimp only
  rw [hz, ite_eq_left rfl]
  have hl2 : ∀ v : BitVec 256, lane64 (v.zeroExtend 512) j = lane64 v j := fun v ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_lane64, getLsbD_lane64, BitVec.getLsbD_setWidth]
    simp [show 64 * j + i < 512 by omega]
  rw [hl2]
  have hl3 : ∀ x : BitVec 128, lane64 (BitVec.extendLanes (simdW := .W256) .W32 .W64 false x) j = (x.extractLsb' (32 * j) 32).zeroExtend 64 := fun x ↦ by
    rw [lane64_eq_lane, BitVec.extendLanes, Lanes.toBitVec]
    exact (lane_ofLanes .W256 .W64 _ _ j hj).trans (lanes_get_ofFn .W64 .W256 _ (by decide) ⟨j, hj⟩)
  refine (hl3 _).trans ?_
  have hW := wordOf_lt_pow m.dmem A 16
  have hw := wordOf_lt_pow m.dmem (A + BitVec.ofNat 64 (4 * j)) 4
  have e1 : (256 : Nat) ^ 16 = 2 ^ 128 := by norm_num
  have e2 : (256 : Nat) ^ 4 = 2 ^ 32 := by norm_num
  have e3 : (256 : Nat) ^ (4 * j) = 2 ^ (32 * j) := by rw [show (256 : Nat) = 2 ^ 8 by norm_num, ← Nat.pow_mul]; congr 1; omega
  have hd := dword_of m.dmem A hj
  rw [e2, e3] at hd
  rw [e1] at hW
  rw [e2] at hw
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ofNat64 (lt_of_lt_of_le hw (by norm_num)), ← hd]
  show (((BitVec.ofInt 128 (wordOf m.dmem A 16 : Int)).extractLsb' (32 * j) 32).setWidth 64).toNat = _
  rw [BitVec.ofInt_natCast, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))

#guard_axioms zx_step

/-! ## The blocks -/

/-- The register `r` as the machine has it. -/
def vat (r : RegMm) : RegMm × List Sym := (r, (List.range 8).map (.vreg r))

/-- The place of the words that the 16-read loop writes, and that of the four-read loop. -/
abbrev dst16 : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .r8) (.lit 4))
abbrev dst4 : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rsi) (.lit 8))

/-- The start of the blocks that store the vector registers. -/
abbrev sV16 : SState := { init [976, 128] [(.rsp, .ptr 0 0)] [] [] [(dst16, 1, 96)] with vregs := [vat .mm0, vat .mm1, vat .mm2, vat .mm3] }
abbrev sV4 : SState := { init [976, 32] [(.rsp, .ptr 0 0)] [] [] [(dst4, 1, 0)] with vregs := [vat .mm0] }

/-- The four words of a vector register, from byte `o` of region 1, newest first. -/
def vwrites (r : RegMm) (o : Nat) : List Write := [⟨1, o + 24, 8, .vreg r 3⟩, ⟨1, o + 16, 8, .vreg r 2⟩, ⟨1, o + 8, 8, .vreg r 1⟩, ⟨1, o, 8, .vreg r 0⟩]

theorem v387 : Runs (sl ec 387 4) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .cond (.not (.cmp .ult .W64 (.reg .r9) (.lit 16))) ".LLeanvmProverExecute_67" ∧ S'.reg .rdx = some (.lit 2305843009213693936) ∧ keepB s0 (.rax :: copyRegs) S' = true := by
  decide +kernel

theorem v391 : Runs (sl ec 391 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .jump ".LLeanvmProverExecute_71" ∧ S'.reg .rcx = some (.lit 0) ∧ keepB s0 (.rdx :: .rax :: copyRegs) S' = true := by
  decide +kernel

theorem v393 : Runs (sl ec 393 9) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.reg .rcx = some (.bin .and .W64 (.reg .r9) (.reg .rdx)) ∧ S'.reg .rsi = some (.bin .and .W64 (.bin .add .W64 (.reg .r9) (.reg .r9)) (.lit 18446744073709551584)) ∧
    S'.reg .rdi = some (.bin .add .W64 (.lit 120) (.bin .add .W64 (.load 0 8 8) (.bin .mul .W64 (.reg .r10) (.lit 8)))) ∧ S'.reg .r8 = some (.lit 0) ∧ keepB s0 (.rdx :: .rax :: copyRegs) S' = true := by
  decide +kernel

/-- The registers that the two loops keep. -/
abbrev vRegs : List Reg64 := .rcx :: .rdx :: .rax :: copyRegs

theorem v402 : Runs (sl ec 402 1) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ keepB s0 (.rdi :: .rsi :: .r8 :: vRegs) S' = true := by
  decide +kernel

theorem v407 : Runs (sl ec 407 7) sV16 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [(1, 0, 128)] = true ∧ noCall x = true ∧
    x = .cond (.not (.cmp .eq .W64 (.reg .rsi) (.bin .add .W64 (.lit 32) (.reg .r8)))) ".LLeanvmProverExecute_68" ∧ S'.mem = vwrites .mm3 96 ++ vwrites .mm2 64 ++ vwrites .mm1 32 ++ vwrites .mm0 0 ∧
    S'.reg .r8 = some (.bin .add .W64 (.lit 32) (.reg .r8)) ∧ keepB sV16 (.rdi :: .rsi :: vRegs) S' = true := by
  decide +kernel

theorem v414 : Runs (sl ec 414 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .cond (.cmp .eq .W64 (.reg .r9) (.reg .rcx)) ".LLeanvmProverExecute_80" ∧ keepB s0 vRegs S' = true := by
  decide +kernel

theorem v416 : Runs (sl ec 416 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .r9) (.lit 12)) (.lit 0)) ".LLeanvmProverExecute_74" ∧ keepB s0 vRegs S' = true := by
  decide +kernel

theorem v418 : Runs (sl ec 418 6) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧
    x = .fall ∧ S'.reg .rsi = some (.reg .rcx) ∧ S'.reg .rcx = some (.bin .and .W64 (.bin .add .W64 (.lit 12) (.reg .rdx)) (.reg .r9)) ∧ keepB s0 (.rax :: copyRegs) S' = true := by
  decide +kernel

theorem v424 : Runs (sl ec 424 1) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .fall ∧ keepB s0 (.rsi :: .rcx :: .rax :: copyRegs) S' = true := by
  decide +kernel

theorem v426 : Runs (sl ec 426 4) sV4 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [(1, 0, 32)] = true ∧ noCall x = true ∧
    x = .cond (.not (.cmp .eq .W64 (.reg .rcx) (.bin .add .W64 (.lit 4) (.reg .rsi)))) ".LLeanvmProverExecute_72" ∧ S'.mem = vwrites .mm0 0 ∧
    S'.reg .rsi = some (.bin .add .W64 (.lit 4) (.reg .rsi)) ∧ keepB sV4 (.rcx :: .rax :: copyRegs) S' = true := by
  decide +kernel

theorem v430 : Runs (sl ec 430 2) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .cond (.cmp .eq .W64 (.reg .r9) (.reg .rcx)) ".LLeanvmProverExecute_80" ∧ keepB s0 (.rcx :: .rax :: copyRegs) S' = true := by
  decide +kernel

theorem v432 : Runs (sl ec 432 1) s0 fun S' x ↦ S'.reg .rsp = some (.ptr 0 0) ∧ writesWithin S' [] = true ∧ noCall x = true ∧ x = .jump ".LLeanvmProverExecute_74" ∧ keepB s0 (.rcx :: .rax :: copyRegs) S' = true := by
  decide +kernel

/-- A load of four reads: `r14 + idx * sc + o`. -/
abbrev zxOp (r : RegMm) (idx : Reg64) (sc : Width) (o : Int64) : Directive :=
  .instr (.avx .W64 .W256 (.vpmovzx .W32 .W64 (.ymm r) (.mem (w := .W128) { base := some (.reg .r14), idx := some { reg := idx, scale := sc }, disp := .int64 o })))

theorem zxOps : ec[403]? = some (zxOp .mm0 .r8 .W16 0) ∧ ec[404]? = some (zxOp .mm1 .r8 .W16 16) ∧ ec[405]? = some (zxOp .mm2 .r8 .W16 32) ∧ ec[406]? = some (zxOp .mm3 .r8 .W16 48) ∧ ec[425]? = some (zxOp .mm0 .rsi .W32 0) := by
  decide +kernel

end ProverX64V3Clmul.Shim.ExecuteExit
