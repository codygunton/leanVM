module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `perf_cores`: the search for a zero byte in the path of `cpu.max` (x86-64)

`CString`'s check, inlined, on the path copied to the frame, `320` bytes above RSP: byte by byte for a short path or
up to an aligned address, `16` bytes at a time (`nulVec_run`), then the rest.
Each theorem runs a loop from its head, at round `i0`, to one of its exits. It reads the `n` bytes at `A`, writes
nothing, and changes only the registers in its `cl`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk wNulShort := run code jumpTargets [1772, 1827,
    1835] 1772 (roS [1] [] [] [((.bin .add .W64 (.reg .rsp) (.reg .rdx)), 0, -320)] [])

end

public section

/-- **A zero byte in a path of at most `15` bytes**: from directive `1772`, the counter `rdx`, `rax` holds the last
count; to `1835` past the last byte, or to
`1827` at the byte `0`. -/
theorem nulShort_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hA : reg st.data .rsp + BitVec.ofNat 64 320 = A)
    (hC : reg st.data .rdx = 0#64 + BitVec.ofNat 64 i0) (hL : reg st.data .rax = 0#64 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 1772)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rdx] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 1835) ∧ reg st'.data .rdx = 0#64 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 1827) ∧ ∃ j < n, reg st'.data .rdx = 0#64 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.rdx] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rdx = 0#64 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 1772)) ?_ ⟨Kp.refl _, i0, hi, rfl, hC, hpc⟩
  clear hi hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hC, hpc⟩
  have hA : reg s.data .rsp + BitVec.ofNat 64 320 = A := by rw [hk.regs .rsp rfl]; exact hA
  have hB : reg s.data .rsp + reg s.data .rdx + BitVec.ofNat 64 320 = A + BitVec.ofNat 64 i := by
    rw [add_swap3, hA, hC, BitVec.zero_add]
  have hL : reg s.data .rax = 0#64 + BitVec.ofNat 64 n := by rw [hk.regs .rax rfl]; exact hL
  refine ro_walk hp wNulShort (by decide +kernel) [.rdx] (by decide +kernel) hpc
    [(reg s.data .rsp + reg s.data .rdx + BitVec.ofNat 64 320, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias320 (y := reg s.data .rsp + reg s.data .rdx) (by evalb) rfl, trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr ⟨hs, i, hi, (hr .rdx _ rfl).trans hC⟩⟩)
  · have e := (hr .rdx _ rfl).trans reg_inc
    have hC' : reg st'.data .rdx = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdx + BitVec.ofNat 64 1 = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    have hne : i + 1 ≠ n := fun h ↦ by
      subst h
      exact c1 (hL.trans x.symm)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, hC', hs⟩)
  · have e := (hr .rdx _ rfl).trans reg_inc
    have hC' : reg st'.data .rdx = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdx + BitVec.ofNat 64 1 = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (c1.symm.trans hL) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wNulHead := run code jumpTargets [1802, 1827,
    1808] 1802 (roS [1] [] [] [((.bin .add .W64 (.reg .rsp) (.reg .rdx)), 0, -320)] [])

end

public section

/-- **A zero byte in the path up to an aligned address**: from directive `1802`, the counter `rdx`, `r12` holds the
last count; to `1808` past the last byte, or to
`1827` at the byte `0`. -/
theorem nulHead_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hA : reg st.data .rsp + BitVec.ofNat 64 320 = A)
    (hC : reg st.data .rdx = 0#64 + BitVec.ofNat 64 i0) (hL : reg st.data .r12 = 0#64 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 1802)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rdx] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 1808) ∧ reg st'.data .rdx = 0#64 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 1827) ∧ ∃ j < n, reg st'.data .rdx = 0#64 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.rdx] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rdx = 0#64 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 1802)) ?_ ⟨Kp.refl _, i0, hi, rfl, hC, hpc⟩
  clear hi hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hC, hpc⟩
  have hA : reg s.data .rsp + BitVec.ofNat 64 320 = A := by rw [hk.regs .rsp rfl]; exact hA
  have hB : reg s.data .rsp + reg s.data .rdx + BitVec.ofNat 64 320 = A + BitVec.ofNat 64 i := by
    rw [add_swap3, hA, hC, BitVec.zero_add]
  have hL : reg s.data .r12 = 0#64 + BitVec.ofNat 64 n := by rw [hk.regs .r12 rfl]; exact hL
  refine ro_walk hp wNulHead (by decide +kernel) [.rdx] (by decide +kernel) hpc
    [(reg s.data .rsp + reg s.data .rdx + BitVec.ofNat 64 320, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias320 (y := reg s.data .rsp + reg s.data .rdx) (by evalb) rfl, trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr ⟨hs, i, hi, (hr .rdx _ rfl).trans hC⟩⟩)
  · have e := (hr .rdx _ rfl).trans reg_inc
    have hC' : reg st'.data .rdx = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdx + BitVec.ofNat 64 1 = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    have hne : i + 1 ≠ n := fun h ↦ by
      subst h
      exact c1 (hL.trans x.symm)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, hC', hs⟩)
  · have e := (hr .rdx _ rfl).trans reg_inc
    have hC' : reg st'.data .rdx = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdx + BitVec.ofNat 64 1 = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (c1.symm.trans hL) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wNulTail := run code jumpTargets [1818, 1825,
    1835] 1818 (roS [1] [] [] [((.bin .add .W64 (.reg .rsi) (.reg .rdx)), 0, 0)] [])

end

public section

/-- **A zero byte in the rest of the path**: from directive `1818`, the counter `rdx`, `rax` holds the last count; to
`1835` past the last byte, or to
`1825` at the byte `0`. -/
theorem nulTail_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rsi + reg st.data .rdx = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rdx = C0 + BitVec.ofNat 64 i0) (hL : reg st.data .rax = C0 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 1818)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rdx] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 1835) ∧ reg st'.data .rdx = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 1825) ∧ ∃ j < n, reg st'.data .rdx = C0 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.rdx] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rsi + reg s.data .rdx = A + BitVec.ofNat 64 i ∧ reg s.data .rdx = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 1818)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : reg s.data .rax = C0 + BitVec.ofNat 64 n := by rw [hk.regs .rax rfl]; exact hL
  refine ro_walk hp wNulTail (by decide +kernel) [.rdx] (by decide +kernel) hpc
    [(reg s.data .rsi + reg s.data .rdx, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr ⟨hs, i, hi, (hr .rdx _ rfl).trans hC⟩⟩)
  · have e := (hr .rdx _ rfl).trans reg_inc
    have hC' : reg st'.data .rdx = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdx + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    have hne : i + 1 ≠ n := fun h ↦ by
      subst h
      exact c1 (hL.trans x.symm)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rsi = reg s.data .rsi from hr .rsi _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .rdx _ rfl).trans reg_inc
    have hC' : reg st'.data .rdx = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdx + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (c1.symm.trans hL) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wNulVec := run code jumpTargets [1784, 1812] 1784 (roS [16, 16] [(".LCPI584_3",
    1)] [((.bin .and .W64 (.ptr 1 0) (.lit 15)), 1)] [((.bin .add .W64 (.reg .rsp) (.reg .rcx)), 0, -320)] [])

end

public section

/-- **`16` bytes at a time**: from directive `1784`, `rcx` a position at most `n - 16`, which is in `rbx`; to `1812`,
the position at most `n`. -/
theorem nulVec_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A : BitVec 64} {n : Nat} (hn : 16 ≤ n)
    (hn64 : n < 2 ^ 64)
    (hrd : Rd st.data.dmem A n) (hA : reg st.data .rsp + BitVec.ofNat 64 320 = A)
    (hc3 : Rd st.data.dmem (Kraken.label! ".LCPI584_3").toBitVec 16)
    (hal : (Kraken.label! ".LCPI584_3").toBitVec.toNat % 16 = 0) (hL : (reg st.data .rbx).toNat = n - 16)
    (hi : (reg st.data .rcx).toNat ≤ n - 16) (hpc : st.pc = Host.addrOf (k + 1784)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rcx, .rdx, .rsi] st.data st'.data ∧ st'.pc = Host.addrOf (k + 1812) ∧
      (reg st'.data .rcx).toNat ≤ n) st := by
  refine loop (fun μ s ↦ Kp [.rcx, .rdx, .rsi] st.data s.data ∧ μ = n - (reg s.data .rcx).toNat ∧
      (reg s.data .rcx).toNat ≤ n - 16 ∧ s.pc = Host.addrOf (k + 1784)) ?_ ⟨Kp.refl _, rfl, hi, hpc⟩
  clear hi hpc
  rintro μ s ⟨hk, rfl, hi, hpc⟩
  have hL : (reg s.data .rbx).toNat = n - 16 := by rw [hk.regs .rbx rfl]; exact hL
  have hA : reg s.data .rsp + BitVec.ofNat 64 320 = A := by rw [hk.regs .rsp rfl]; exact hA
  have hlt := (reg s.data .rbx).isLt
  have ha : reg s.data .rsp + reg s.data .rcx + BitVec.ofNat 64 320 = A + BitVec.ofNat 64 (reg s.data .rcx).toNat := by
    rw [add_swap3, hA, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ro_walk hp wNulVec (by decide +kernel) [.rcx, .rdx, .rsi] (by decide +kernel) hpc
    [(reg s.data .rsp + reg s.data .rcx + BitVec.ofNat 64 320, 16), ((Kraken.label! ".LCPI584_3").toBitVec, 16)]
    ⟨rfl, rfl, trivial⟩ rfl
    ⟨by rw [ha, hk.mem]; exact hrd.sub (by omega) (by omega), by rw [hk.mem]; exact hc3, trivial⟩ ⟨rfl, trivial⟩
    ⟨aligned_bound (k := 4) (by decide) hal, trivial⟩
    ⟨alias320 (y := reg s.data .rsp + reg s.data .rcx) (by evalb) rfl, trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · have e : reg st'.data .rcx = reg s.data .rcx := hr .rcx _ rfl
    exact .done _ (.inl ⟨hk.trans hk', hs, by rw [e]; omega⟩)
  · have e := hr .rcx _ rfl
    have c1 := hc.1
    evals at e c1
    have x : (BitVec.ofNat 64 16 + reg s.data .rcx).toNat = (reg s.data .rcx).toNat + 16 := by
      rw [nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]; omega
    rw [x, hL] at c1
    exact .done _ (.inr ⟨n - ((reg s.data .rcx).toNat + 16), by omega, hk.trans hk', by rw [e, x],
      by rw [e, x]; omega, hs⟩)
  · have e := hr .rcx _ rfl
    evals at e
    have x : (BitVec.ofNat 64 16 + reg s.data .rcx).toNat = (reg s.data .rcx).toNat + 16 := by
      rw [nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]; omega
    exact .done _ (.inl ⟨hk.trans hk', hs, by rw [e, x]; omega⟩)

end

end ProverAsm.Runtime.Topo.PerfCores
