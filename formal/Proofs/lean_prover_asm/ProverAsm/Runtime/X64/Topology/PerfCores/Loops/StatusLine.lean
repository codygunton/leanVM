module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `perf_cores`: the search for a newline in the process status (x86-64)

`memchr`, inlined: byte by byte for a short slice or up to an aligned address, `16` bytes at a time
(`stVec_run`), then the rest.
Each theorem runs a loop from its head, at round `i0`, to one of its exits. It reads the `n` bytes at `A`, writes
nothing, and changes only the registers in its `cl`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk wStShort := run code jumpTargets [708, 774,
    714] 708 (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .rdi)), 0, 0)] [])

end

public section

/-- **A newline in the last `15` bytes of the status**: from directive `708`, the counter `rdi`, `rdx` holds the last
count; to `714` past the last byte, or to
`774` at the byte `10`. -/
theorem stShort_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rcx + reg st.data .rdi = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rdi = C0 + BitVec.ofNat 64 i0) (hL : reg st.data .rdx = C0 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 708)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rdi] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 714) ∧ reg st'.data .rdi = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 774) ∧ ∃ j < n, reg st'.data .rdi = C0 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.rdi] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rcx + reg s.data .rdi = A + BitVec.ofNat 64 i ∧ reg s.data .rdi = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 708)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : reg s.data .rdx = C0 + BitVec.ofNat 64 n := by rw [hk.regs .rdx rfl]; exact hL
  refine ro_walk hp wStShort (by decide +kernel) [.rdi] (by decide +kernel) hpc
    [(reg s.data .rcx + reg s.data .rdi, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr ⟨hs, i, hi, (hr .rdi _ rfl).trans hC⟩⟩)
  · have e := (hr .rdi _ rfl).trans reg_inc
    have hC' : reg st'.data .rdi = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdi + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    have hne : i + 1 ≠ n := fun h ↦ by
      subst h
      exact c1 (hL.trans x.symm)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rcx = reg s.data .rcx from hr .rcx _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .rdi _ rfl).trans reg_inc
    have hC' : reg st'.data .rdi = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdi + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (c1.symm.trans hL) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wStHead := run code jumpTargets [728, 772,
    734] 728 (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .rdi)), 0, 0)] [])

end

public section

/-- **A newline in the status up to an aligned address**: from directive `728`, the counter `rdi`, `rsi` holds the
last count; to `734` past the last byte, or to
`772` at the byte `10`. -/
theorem stHead_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rcx + reg st.data .rdi = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rdi = C0 + BitVec.ofNat 64 i0) (hL : reg st.data .rsi = C0 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 728)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rdi] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 734) ∧ reg st'.data .rdi = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 772) ∧ ∃ j < n, reg st'.data .rdi = C0 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.rdi] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rcx + reg s.data .rdi = A + BitVec.ofNat 64 i ∧ reg s.data .rdi = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 728)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : reg s.data .rsi = C0 + BitVec.ofNat 64 n := by rw [hk.regs .rsi rfl]; exact hL
  refine ro_walk hp wStHead (by decide +kernel) [.rdi] (by decide +kernel) hpc
    [(reg s.data .rcx + reg s.data .rdi, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr ⟨hs, i, hi, (hr .rdi _ rfl).trans hC⟩⟩)
  · have e := (hr .rdi _ rfl).trans reg_inc
    have hC' : reg st'.data .rdi = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdi + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    have hne : i + 1 ≠ n := fun h ↦ by
      subst h
      exact c1 (hL.trans x.symm)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rcx = reg s.data .rcx from hr .rcx _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .rdi _ rfl).trans reg_inc
    have hC' : reg st'.data .rdi = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdi + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (c1.symm.trans hL) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wStTail := run code jumpTargets [763, 770,
    769] 763 (roS [1] [] [] [((.bin .add .W64 (.reg .rdx) (.reg .rdi)), 0, 0)] [])

end

public section

/-- **A newline in the rest of the status**: from directive `763`, the counter `rdi`, `r8` holds the last count; to
`769` past the last byte, or to
`770` at the byte `10`. -/
theorem stTail_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rdx + reg st.data .rdi = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rdi = C0 + BitVec.ofNat 64 i0) (hL : reg st.data .r8 = C0 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 763)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rdi] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 769) ∧ reg st'.data .rdi = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 770) ∧ ∃ j < n, reg st'.data .rdi = C0 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.rdi] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rdx + reg s.data .rdi = A + BitVec.ofNat 64 i ∧ reg s.data .rdi = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 763)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : reg s.data .r8 = C0 + BitVec.ofNat 64 n := by rw [hk.regs .r8 rfl]; exact hL
  refine ro_walk hp wStTail (by decide +kernel) [.rdi] (by decide +kernel) hpc
    [(reg s.data .rdx + reg s.data .rdi, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr ⟨hs, i, hi, (hr .rdi _ rfl).trans hC⟩⟩)
  · have e := (hr .rdi _ rfl).trans reg_inc
    have hC' : reg st'.data .rdi = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdi + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    have hne : i + 1 ≠ n := fun h ↦ by
      subst h
      exact c1 (hL.trans x.symm)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rdx = reg s.data .rdx from hr .rdx _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .rdi _ rfl).trans reg_inc
    have hC' : reg st'.data .rdi = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdi + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (c1.symm.trans hL) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wStVec := run code jumpTargets [739, 754] 739 (roS [16, 16] [(".LCPI584_2", 1)] []
  [((.bin .add .W64 (.reg .rcx) (.reg .rsi)), 0, 0)] [.mm2, .mm3])

end

public section

/-- **`16` bytes at a time**: from directive `739`, `rsi` a position at most `n - 16`, which is in `rdi`; to `754`,
the position at most `n`. -/
theorem stVec_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A : BitVec 64} {n : Nat} (hn : 16 ≤ n)
    (hn64 : n < 2 ^ 64)
    (hrd : Rd st.data.dmem A n) (hA : reg st.data .rcx = A) (hc2 : Rd st.data.dmem (Kraken.label!
      ".LCPI584_2").toBitVec 16)
    (hL : (reg st.data .rdi).toNat = n - 16)
    (hi : (reg st.data .rsi).toNat ≤ n - 16) (hpc : st.pc = Host.addrOf (k + 739)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rsi, .r8, .r9] st.data st'.data ∧
      st'.pc = Host.addrOf (k + 754) ∧ (reg st'.data .rsi).toNat ≤ n) st := by
  refine loop (fun μ s ↦ Kp [.rsi, .r8, .r9] st.data s.data ∧ μ = n - (reg s.data .rsi).toNat ∧
      (reg s.data .rsi).toNat ≤ n - 16 ∧ s.pc = Host.addrOf (k + 739)) ?_ ⟨Kp.refl _, rfl, hi, hpc⟩
  clear hi hpc
  rintro μ s ⟨hk, rfl, hi, hpc⟩
  have hL : (reg s.data .rdi).toNat = n - 16 := by rw [hk.regs .rdi rfl]; exact hL
  have hA : reg s.data .rcx = A := by rw [hk.regs .rcx rfl]; exact hA
  have hlt := (reg s.data .rdi).isLt
  have ha : reg s.data .rcx + reg s.data .rsi = A + BitVec.ofNat 64 (reg s.data .rsi).toNat := by
    rw [hA, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ro_walk hp wStVec (by decide +kernel) [.rsi, .r8, .r9] (by decide +kernel) hpc
    [(reg s.data .rcx + reg s.data .rsi, 16), ((Kraken.label! ".LCPI584_2").toBitVec, 16)] ⟨rfl, rfl, trivial⟩ rfl
    ⟨by rw [ha, hk.mem]; exact hrd.sub (by omega) (by omega), by rw [hk.mem]; exact hc2, trivial⟩ ⟨rfl, trivial⟩
    trivial ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · have e : reg st'.data .rsi = reg s.data .rsi := hr .rsi _ rfl
    exact .done _ (.inl ⟨hk.trans hk', hs, by rw [e]; omega⟩)
  · have e := hr .rsi _ rfl
    evals at e
    have x : (BitVec.ofNat 64 16 + reg s.data .rsi).toNat = (reg s.data .rsi).toNat + 16 := by
      rw [nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]; omega
    exact .done _ (.inl ⟨hk.trans hk', hs, by rw [e, x]; omega⟩)
  · have e := hr .rsi _ rfl
    have c1 := hc.1
    evals at e c1
    have x : (BitVec.ofNat 64 16 + reg s.data .rsi).toNat = (reg s.data .rsi).toNat + 16 := by
      rw [nadd (by rw [nlit (by omega)]; omega), nlit (by omega)]; omega
    rw [x, hL] at c1
    exact .done _ (.inr ⟨n - ((reg s.data .rsi).toNat + 16), by omega, hk.trans hk', by rw [e, x],
      by rw [e, x]; omega, hs⟩)

end

end ProverAsm.Runtime.Topo.PerfCores
