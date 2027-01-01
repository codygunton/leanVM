module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `perf_cores`: the search for a `,` in the controllers of a cgroup line (x86-64)

`memchr`, inlined: byte by byte for a short slice or up to an aligned address, `16` bytes at a time
(`cgVec_run`), then the rest.
Each theorem runs a loop from its head, at round `i0`, to one of its exits. It reads the `n` bytes at `A`, writes
nothing, and changes only the registers in its `cl`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk wCgShort := run code jumpTargets [272, 339,
    278] 272 (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .r8)), 0, 0)] [])

end

public section

/-- **A `,` in the last `15` bytes of the controllers of a `/proc/self/cgroup` line**: from directive `272`, the
counter `r8`, `rdx` holds the last count; to `278` past the last byte, or to
`339` at the byte `44`. -/
theorem cgShort_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rcx + reg st.data .r8 = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .r8 = C0 + BitVec.ofNat 64 i0) (hL : reg st.data .rdx = C0 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 272)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.r8] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 278) ∧ reg st'.data .r8 = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 339) ∧ ∃ j < n, reg st'.data .r8 = C0 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.r8] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rcx + reg s.data .r8 = A + BitVec.ofNat 64 i ∧ reg s.data .r8 = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 272)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : reg s.data .rdx = C0 + BitVec.ofNat 64 n := by rw [hk.regs .rdx rfl]; exact hL
  refine ro_walk hp wCgShort (by decide +kernel) [.r8] (by decide +kernel) hpc
    [(reg s.data .rcx + reg s.data .r8, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr ⟨hs, i, hi, (hr .r8 _ rfl).trans hC⟩⟩)
  · have e := (hr .r8 _ rfl).trans reg_inc
    have hC' : reg st'.data .r8 = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .r8 + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    have hne : i + 1 ≠ n := fun h ↦ by
      subst h
      exact c1 (hL.trans x.symm)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rcx = reg s.data .rcx from hr .rcx _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .r8 _ rfl).trans reg_inc
    have hC' : reg st'.data .r8 = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .r8 + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (c1.symm.trans hL) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wCgHead := run code jumpTargets [292, 339, 298] 292 (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .r8)),
    0, 0)] [])

end

public section

/-- **A `,` in the controllers up to an aligned address**: from directive `292`, the counter `r8`, `rsi` holds the
last count; to `298` past the last byte, or to
`339` at the byte `44`. -/
theorem cgHead_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rcx + reg st.data .r8 = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .r8 = C0 + BitVec.ofNat 64 i0) (hL : reg st.data .rsi = C0 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 292)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.r8] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 298) ∧ reg st'.data .r8 = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 339) ∧ ∃ j < n, reg st'.data .r8 = C0 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.r8] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rcx + reg s.data .r8 = A + BitVec.ofNat 64 i ∧ reg s.data .r8 = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 292)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : reg s.data .rsi = C0 + BitVec.ofNat 64 n := by rw [hk.regs .rsi rfl]; exact hL
  refine ro_walk hp wCgHead (by decide +kernel) [.r8] (by decide +kernel) hpc
    [(reg s.data .rcx + reg s.data .r8, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr ⟨hs, i, hi, (hr .r8 _ rfl).trans hC⟩⟩)
  · have e := (hr .r8 _ rfl).trans reg_inc
    have hC' : reg st'.data .r8 = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .r8 + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    have hne : i + 1 ≠ n := fun h ↦ by
      subst h
      exact c1 (hL.trans x.symm)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rcx = reg s.data .rcx from hr .rcx _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .r8 _ rfl).trans reg_inc
    have hC' : reg st'.data .r8 = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .r8 + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (c1.symm.trans hL) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wCgTail := run code jumpTargets [330, 337, 336] 330 (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .r8)),
    0, 0)] [])

end

public section

/-- **A `,` in the rest of the controllers**: from directive `330`, the counter `r8`, `rdx` holds the last count; to
`336` past the last byte, or to
`337` at the byte `44`. -/
theorem cgTail_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rcx + reg st.data .r8 = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .r8 = C0 + BitVec.ofNat 64 i0) (hL : reg st.data .rdx = C0 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 330)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.r8] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 336) ∧ reg st'.data .r8 = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 337) ∧ ∃ j < n, reg st'.data .r8 = C0 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.r8] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rcx + reg s.data .r8 = A + BitVec.ofNat 64 i ∧ reg s.data .r8 = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 330)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : reg s.data .rdx = C0 + BitVec.ofNat 64 n := by rw [hk.regs .rdx rfl]; exact hL
  refine ro_walk hp wCgTail (by decide +kernel) [.r8] (by decide +kernel) hpc
    [(reg s.data .rcx + reg s.data .r8, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr ⟨hs, i, hi, (hr .r8 _ rfl).trans hC⟩⟩)
  · have e := (hr .r8 _ rfl).trans reg_inc
    have hC' : reg st'.data .r8 = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .r8 + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    have hne : i + 1 ≠ n := fun h ↦ by
      subst h
      exact c1 (hL.trans x.symm)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rcx = reg s.data .rcx from hr .rcx _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .r8 _ rfl).trans reg_inc
    have hC' : reg st'.data .r8 = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .r8 + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (c1.symm.trans hL) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wCgVec := run code jumpTargets [305, 319] 305 (roS [16, 16] [(".LCPI584_2", 1)] []
  [((.bin .add .W64 (.reg .rcx) (.reg .rsi)), 0, 0)] [.mm2, .mm3])

end

public section

/-- **`16` bytes at a time**: from directive `305`, `rsi` a position at most `n - 16`, which is in `r8`; to `319`,
the position at most `n`. -/
theorem cgVec_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A : BitVec 64} {n : Nat} (hn : 16 ≤ n)
    (hn64 : n < 2 ^ 64)
    (hrd : Rd st.data.dmem A n) (hA : reg st.data .rcx = A) (hc2 : Rd st.data.dmem (Kraken.label!
      ".LCPI584_2").toBitVec 16)
    (hL : (reg st.data .r8).toNat = n - 16)
    (hi : (reg st.data .rsi).toNat ≤ n - 16) (hpc : st.pc = Host.addrOf (k + 305)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rsi, .r9, .r10] st.data st'.data ∧
      st'.pc = Host.addrOf (k + 319) ∧ (reg st'.data .rsi).toNat ≤ n) st := by
  refine loop (fun μ s ↦ Kp [.rsi, .r9, .r10] st.data s.data ∧ μ = n - (reg s.data .rsi).toNat ∧
      (reg s.data .rsi).toNat ≤ n - 16 ∧ s.pc = Host.addrOf (k + 305)) ?_ ⟨Kp.refl _, rfl, hi, hpc⟩
  clear hi hpc
  rintro μ s ⟨hk, rfl, hi, hpc⟩
  have hL : (reg s.data .r8).toNat = n - 16 := by rw [hk.regs .r8 rfl]; exact hL
  have hA : reg s.data .rcx = A := by rw [hk.regs .rcx rfl]; exact hA
  have hlt := (reg s.data .r8).isLt
  have ha : reg s.data .rcx + reg s.data .rsi = A + BitVec.ofNat 64 (reg s.data .rsi).toNat := by
    rw [hA, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ro_walk hp wCgVec (by decide +kernel) [.rsi, .r9, .r10] (by decide +kernel) hpc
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
