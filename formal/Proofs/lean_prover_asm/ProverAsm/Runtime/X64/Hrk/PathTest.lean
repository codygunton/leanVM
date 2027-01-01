module

public import ProverAsm.Runtime.X64.Hrk.Steps
public import Elf.X64.Sym.Cfg.Div
import all Kraken.X64.Semantics
import all ProverAsm.Runtime.X64.Hrk.CalleeWalks

/-!
# `DEVICE`'s closure: the vector registers of its test of the path

`step_zx`, `step_pack`: the two instructions that the executor has no rule for. `zeroW_mem`: the comparison of the path's
second word with zero gives one of the 16 words of `masks`, whatever the stack's three bytes behind the path.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le

public section

/-- Register `r` holds the words `a` and `b`, the rest zero. -/
@[expose] def Two (m : MachineData) (r : RegMm) (a b : Nat) : Prop :=
  ∀ i, i < 8 → lane64 (m.zmms.get512 r) i = BitVec.ofNat 64 ([a, b].getD i 0)

theorem two_eval (env : Env) [Kraken.Labels] (a b i : Nat) :
    (vlaneAt [.lit a, .lit b] i).eval env = BitVec.ofNat 64 ([a, b].getD i 0) := by
  unfold vlaneAt
  match i with
  | 0 | 1 | _ + 2 => rfl

/-- The register's words in a walk's state are the machine's. -/
theorem Two.of [Kraken.Labels] {m : MachineData} {env : Env} {S : SState} {r : RegMm} {a b : Nat} (hm : Match env S m)
    (h : S.vreg r = some [.lit a, .lit b]) : Two m r a b := fun i hi ↦ by
  rw [hm.vregs r _ h i (show 64 * i < 512 by omega), two_eval]

theorem Two.ok [Kraken.Labels] {m : MachineData} {env : Env} {r : RegMm} {a b : Nat} (h : Two m r a b) :
    VecOk env [.lit a, .lit b] (m.zmms.get512 r) := fun i hi ↦ by
  have hi : 64 * i < 512 := hi
  rw [h i (by omega), two_eval]

/-- The register's value, from its words. -/
theorem Two.val {m : MachineData} {r : RegMm} {a b : Nat} (h : Two m r a b) {x : BitVec 512}
    (hx : ∀ i < 8, lane64 x i = BitVec.ofNat 64 ([a, b].getD i 0)) : m.zmms.get512 r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi : i < 512 := hi
  have := congrArg (·.getLsbD (i % 64)) ((h (i / 64) (by omega)).trans (hx (i / 64) (by omega)).symm)
  simp only [getLsbD_lane64, show i % 64 < 64 by omega, decide_true, Bool.true_and,
    show 64 * (i / 64) + i % 64 = i by omega] at this
  exact this

end

namespace Dev

open ProverX64V3Clmul.Runtime.DeviceInit (code jumpTargets)

public section

/-- The path's bytes, as the closure stores them, and the constant's, as the walks take them. -/
theorem path_bytes : (∀ i (h : i < 8), some (UInt8.ofNat (7021803615734293551 / 256 ^ i)) = some (urandomPath[i]'(by
      show i < 13
      omega))) ∧
    (∀ i (h : i < 4), some (UInt8.ofNat (1836016750 / 256 ^ i)) = some (urandomPath[8 + i]'(by
      show 8 + i < 13
      omega))) ∧ some (UInt8.ofNat (0 / 256 ^ 0)) = some (urandomPath[12]'(by decide)) := by decide

theorem mask_bytes : (∀ i (h : i < 8), some (pathMask[0 + i]'(by
      show 0 + i < 16
      omega)) = some (byteOf (BitVec.ofNat 64 0) i)) ∧
    ∀ i (h : i < 8), some (pathMask[8 + i]'(by
      show 8 + i < 16
      omega)) = some (byteOf (BitVec.ofNat 64 0x0003000200010000) i) := by decide

/-- What `maskOk` says. -/
theorem maskOk_run {v : Nat} (h : maskOk v = true) : ∃ lf, run code jumpTargets [] 29 (maskS v) = some [lf] ∧
    lf.stop = .stuck 34 ∧ lf.S.mem = [] ∧ lf.S.vreg .mm0 = some [.lit tops, .lit tops] ∧
      ∀ r ∈ [Reg64.rsp, .rbp, .rbx, .r12, .r13, .r14, .r15], lf.S.reg r = (maskS v).reg r := by
  unfold maskOk at h
  generalize run code jumpTargets [] 29 (maskS v) = o at h ⊢
  match o, h with
  | some [lf], h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨lf, rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

section
variable [Host] {m : MachineData} {k : Nat}

omit [Host] in
/-- A write of a vector register leaves the other registers, the memory and the direction flag. -/
theorem setAvxReg_keep (m : MachineData) {w : AvxWidth} (r : AvxReg w) (v : w.type) :
    (m.setAvxReg r v).regs = m.regs ∧ (m.setAvxReg r v).dmem = m.dmem ∧ (m.setAvxReg r v).df = m.df :=
  ⟨rfl, rfl, rfl⟩

omit [Host] in
/-- A write of a vector register, seen in each. -/
theorem setAvxReg_get (m : MachineData) (r r' : RegMm) (v : BitVec 128) :
    (m.setAvxReg (.xmm r) v).zmms.get512 r' = if r = r' then v.zeroExtend 512 else m.zmms.get512 r' :=
  get512_set512 m.zmms r r' (v.zeroExtend 512)

omit [Host] in
theorem zmms_get (m : MachineData) (r : RegMm) : m.zmms.get (.xmm r) = (m.zmms.get512 r).setWidth 128 := rfl

/-- **The two vector instructions the executor has no rule for** write their register only: here `vpmovzxbw`, the low
bytes widened. -/
theorem step_zx (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 26)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 27) ∧ st'.data.regs = st.data.regs ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df ∧
      (∀ r, .mm3 ≠ r → st'.data.zmms.get512 r = st.data.zmms.get512 r) ∧
      (Two st.data .mm3 ones 0 → Two st'.data .mm3 ffs ffs)) st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  have hc : ProverX64V3Clmul.Runtime.DeviceInit.code[26]? = some (.instr (.avx .W64 .W128 (.vpmovzx .W8 .W16 (.xmm .mm3) (.avx (.xmm .mm3))))) := by
    decide +kernel
  refine Eventually.step1 (Host.eventually_of_interpE (env := Env.ofMachine m []) (Cfg.placed_infix hp hc) ?_)
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interpLowBytes]
  have hk := setAvxReg_keep m (w := .W128)
  refine ⟨rfl, (hk _ _).1, (hk _ _).2.1, (hk _ _).2.2, fun r hr ↦ (setAvxReg_get m _ _ _).trans (ite_eq_right hr),
    fun h i hi ↦ ?_⟩
  rw [setAvxReg_get, ite_eq_left rfl, zmms_get, h.val (x := BitVec.ofNat 512 ones) (by decide +kernel)]
  revert i
  decide +kernel

/-- `vpacksswb`: the 16-bit parts packed to bytes. -/
theorem step_pack (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 34)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 35) ∧ st'.data.regs = st.data.regs ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df ∧
      (Two st.data .mm0 tops tops → Two st'.data .mm0 signs signs)) st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  have hc : ProverX64V3Clmul.Runtime.DeviceInit.code[34]? = some (.instr (.avx .W64 .W128 (.vpackss .W8 (.avx (.xmm .mm0)) (.avx (.xmm .mm0))
      (.avx (.xmm .mm0))))) := by decide +kernel
  refine Eventually.step1 (Host.eventually_of_interpE (env := Env.ofMachine m []) (Cfg.placed_infix hp hc) ?_)
  simp only [Directive.interp, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx]
  have hk := setAvxReg_keep m (w := .W128)
  refine ⟨rfl, (hk _ _).1, (hk _ _).2.1, (hk _ _).2.2, fun h i hi ↦ ?_⟩
  rw [setAvxReg_get, ite_eq_left rfl, zmms_get, h.val (x := BitVec.ofNat 512 (tops + tops * 2 ^ 64)) (by decide +kernel)]
  revert i
  decide +kernel

omit [Host] in
/-- A register's atoms are its words. -/
theorem vecOk_atom [Kraken.Labels] {E : Env} {r : RegMm} (h : E.zmms r = m.zmms.get512 r) :
    VecOk E (vatom r).2 (m.zmms.get512 r) := fun j hj ↦ by
  have hj' : 64 * j < 512 := hj
  have hj8 : j < 8 := by omega
  rw [← h, vatom, vlaneAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj8]
  rfl

/-- The comparison of byte `i` of the path's second word with zero, and its byte of the result. -/
@[expose] def zeroB (i : Nat) : SBool := .cmp .eq .W64 (.un (.bytes i 1) .W64 (.load 0 16 8)) (.lit 0)
@[expose] def zeroV (i : Nat) : Sym := .bin .shl .W64 (.ite (zeroB i) (.lit 255) (.lit 0)) (.lit (8 * i))

/-- The comparison's word. -/
@[expose] def zeroW : Sym :=
  .bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64 (.bin .or .W64
    (zeroV 0) (zeroV 1)) (zeroV 2)) (zeroV 3)) (zeroV 4)) (zeroV 5)) (zeroV 6)) (zeroV 7)

omit [Host] in
/-- **The comparison's word is one of `masks`**, whatever the path's last three bytes. -/
theorem zeroW_mem [Kraken.Labels] {E : Env} (hX : ((Sym.load 0 16 8).eval E).toNat % 2 ^ 32 = 1836016750) :
    ∃ v ∈ masks, zeroW.eval E = BitVec.ofNat 64 v := by
  have hz : ∀ i < 4, (zeroB i).eval E = false := fun i hi ↦ by
    rw [zeroB, eq64]
    refine decide_eq_false fun h ↦ ?_
    have h1 : (Sym.un (.bytes i 1) .W64 (.load 0 16 8)).eval E =
        BitVec.ofNat 64 (((Sym.load 0 16 8).eval E).toNat / 2 ^ (8 * i) % 2 ^ 8) := by
      simp only [Sym.eval, UnOp.apply, NativeRustcX64.Sym.bytesOf]
    generalize ((Sym.load 0 16 8).eval E).toNat = X at hX h1
    have h2 := congrArg BitVec.toNat (h1.symm.trans h)
    rw [BitVec.toNat_ofNat] at h2
    change _ = 0 at h2
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => omega
    | _ + 4, h => omega
  have hv : ∀ i, (zeroV i).eval E = BinOp.apply .shl .W64
      (if (zeroB i).eval E = true then BitVec.ofNat 64 255 else BitVec.ofNat 64 0) (BitVec.ofNat 64 (8 * i)) := fun i ↦ by
    rw [zeroV]
    simp only [Sym.eval]
  rw [zeroW, or64, or64, or64, or64, or64, or64, or64, hv, hv, hv, hv, hv, hv, hv, hv, hz 0 (by decide), hz 1 (by decide),
    hz 2 (by decide), hz 3 (by decide)]
  generalize (zeroB 4).eval E = c4
  generalize (zeroB 5).eval E = c5
  generalize (zeroB 6).eval E = c6
  generalize (zeroB 7).eval E = c7
  cases c4 <;> cases c5 <;> cases c6 <;> cases c7 <;> decide +kernel

omit [Host] in
/-- The low half of a word. -/
theorem low_word {d : DataMem} {a : BitVec 64} {w v : Nat} (h : WordAt d a 8 w) (h' : WordAt d a 4 v) (hv : v < 2 ^ 32) :
    w % 2 ^ 32 = v := by
  have b : ∀ i < 4, w / 256 ^ i % 256 = v / 256 ^ i % 256 := fun i hi ↦ by
    have h1 := congrArg UInt8.toNat (Option.some.inj ((h.byte (i := i) (by omega)).symm.trans (h'.byte hi)))
    rwa [UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at h1
  have b0 := b 0 (by decide)
  have b1 := b 1 (by decide)
  have b2 := b 2 (by decide)
  have b3 := b 3 (by decide)
  simp only [Nat.pow_zero, Nat.div_one, Nat.reducePow] at b0 b1 b2 b3
  omega

end

end

end Dev

end ProverAsm.Runtime.Hrk
