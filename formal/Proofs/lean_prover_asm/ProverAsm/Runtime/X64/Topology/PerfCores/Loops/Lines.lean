module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `perf_cores`: the lines of `/proc/self/cgroup` and `cpu.max` (x86-64)

Three searches in one line of `/proc/self/cgroup` (its end and its first two `:`), and the short search for the
second space of `cpu.max`.
Each theorem runs a loop from its head, at round `i0`, to one of its exits. It reads the `n` bytes at `A`, writes
nothing, and changes only the registers in its `cl`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk wLineEnd := run code jumpTargets [158, 173,
    167] 158 (roS [1] [] [] [((.bin .add .W64 (.reg .rax) (.reg .rcx)), 0, 0)] [])

end

public section

/-- **The end of a line of `/proc/self/cgroup`**: from directive `158`, the counter `rcx`, `rdx` points to the end; to
`167` past the last byte, or to
`173` at the byte `10`. -/
theorem lineEnd_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rax + reg st.data .rcx = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rcx = C0 + BitVec.ofNat 64 i0) (hL : reg st.data .rdx = A + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 158)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rcx, .rsi, .rbp] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 167) ∧ reg st'.data .rcx = C0 + BitVec.ofNat 64 n ∧ ¬ (reg st'.data .rbp).setWidth 8
        = 10#8) ∨
        (st'.pc = Host.addrOf (k + 173) ∧ ∃ j < n, reg st'.data .rcx = C0 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.rcx, .rsi, .rbp] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rax + reg s.data .rcx = A + BitVec.ofNat 64 i ∧ reg s.data .rcx = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 158)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : reg s.data .rdx = A + BitVec.ofNat 64 n := by rw [hk.regs .rdx rfl]; exact hL
  refine ro_walk hp wLineEnd (by decide +kernel) [.rcx, .rsi, .rbp] (by decide +kernel) hpc
    [(reg s.data .rax + reg s.data .rcx, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr ⟨hs, i, hi, (hr .rcx _ rfl).trans hC⟩⟩)
  · have e := (hr .rcx _ rfl).trans reg_inc
    have hC' : reg st'.data .rcx = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rax + reg s.data .rcx + BitVec.ofNat 64 1 = A + BitVec.ofNat 64 (i + 1) := by rw [hB, adv1]
    have hne : i + 1 ≠ n := fun h ↦ by
      subst h
      exact c1 (x.trans hL.symm)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rax = reg s.data .rax from hr .rax _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .rcx _ rfl).trans reg_inc
    have hC' : reg st'.data .rcx = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rax + reg s.data .rcx + BitVec.ofNat 64 1 = A + BitVec.ofNat 64 (i + 1) := by rw [hB, adv1]
    obtain rfl : i + 1 = n := count_inj x (c1.trans hL) (by omega) hn
    refine .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC', ?_⟩⟩)
    have c2 := hc.2.1
    rw [show reg st'.data .rbp = _ from hr .rbp _ rfl]
    simp only [SBool.eval, CmpOp.apply, beq_eq_false_iff_ne, ne_eq] at c2
    exact c2

end

@[expose] public section

sym_walk wColon1 := run code jumpTargets [183, 196,
    189] 183 (roS [1] [] [] [((.bin .add .W64 (.reg .rax) (.reg .rdi)), 0, 0)] [])

end

public section

/-- **The first `:` of a line of `/proc/self/cgroup`**: from directive `183`, the counter `rdi`, `rcx` holds the last
count; to `189` past the last byte, or to
`196` at the byte `58`. -/
theorem colon1_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rax + reg st.data .rdi = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rdi = C0 + BitVec.ofNat 64 i0) (hL : reg st.data .rcx = C0 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 183)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rdi] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 189) ∧ reg st'.data .rdi = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 196) ∧ ∃ j < n, reg st'.data .rdi = C0 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.rdi] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rax + reg s.data .rdi = A + BitVec.ofNat 64 i ∧ reg s.data .rdi = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 183)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : reg s.data .rcx = C0 + BitVec.ofNat 64 n := by rw [hk.regs .rcx rfl]; exact hL
  refine ro_walk hp wColon1 (by decide +kernel) [.rdi] (by decide +kernel) hpc
    [(reg s.data .rax + reg s.data .rdi, 1)] ⟨rfl, trivial⟩ rfl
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
    rw [show reg st'.data .rax = reg s.data .rax from hr .rax _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .rdi _ rfl).trans reg_inc
    have hC' : reg st'.data .rdi = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdi + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (c1.symm.trans hL) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wColon2 := run code jumpTargets [207, 233,
    215] 207 (roS [1] [] [] [((.bin .add .W64 (.reg .rsi) (.reg .rdx)), 0, 0)] [])

end

public section

/-- **The second `:` of a line of `/proc/self/cgroup`**: from directive `207`, the counter `rdx`, the counter and
`rdi` add up to `0` at the end; to `215` past the last byte, or to
`233` at the byte `58`. -/
theorem colon2_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rsi + reg st.data .rdx = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rdx = C0 + BitVec.ofNat 64 i0) (hL : C0 + BitVec.ofNat 64 n + reg st.data .rdi = 0#64)
    (hpc : st.pc = Host.addrOf (k + 207)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rax, .rdx, .r12] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 215) ∧ reg st'.data .rdx = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 233) ∧ ∃ j < n, reg st'.data .rdx = C0 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.rax, .rdx, .r12] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rsi + reg s.data .rdx = A + BitVec.ofNat 64 i ∧ reg s.data .rdx = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 207)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : C0 + BitVec.ofNat 64 n + reg s.data .rdi = 0#64 := by rw [hk.regs .rdi rfl]; exact hL
  refine ro_walk hp wColon2 (by decide +kernel) [.rax, .rdx, .r12] (by decide +kernel) hpc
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
      exact c1 (by rw [x]; exact hL)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rsi = reg s.data .rsi from hr .rsi _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .rdx _ rfl).trans reg_inc
    have hC' : reg st'.data .rdx = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rdx + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (add_rcancel (c1.trans hL.symm)) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wSplitSp := run code jumpTargets [2078, 2091,
    2106] 2078 (roS [1] [] [] [((.bin .add .W64 (.reg .rsi) (.reg .rdx)), 0, 0)] [])

end

public section

/-- **A space in the last `15` bytes of the first line of `cpu.max`**: from directive `2078`, the counter `rdx`, `rax`
holds the last count; to `2106` past the last byte, or to
`2091` at the byte `32`. -/
theorem splitSp_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rsi + reg st.data .rdx = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rdx = C0 + BitVec.ofNat 64 i0) (hL : reg st.data .rax = C0 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 2078)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rdx] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 2106) ∧ reg st'.data .rdx = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 2091) ∧ ∃ j < n, reg st'.data .rdx = C0 + BitVec.ofNat 64 j))) st := by
  refine loop (fun μ s ↦ Kp [.rdx] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rsi + reg s.data .rdx = A + BitVec.ofNat 64 i ∧ reg s.data .rdx = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 2078)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : reg s.data .rax = C0 + BitVec.ofNat 64 n := by rw [hk.regs .rax rfl]; exact hL
  refine ro_walk hp wSplitSp (by decide +kernel) [.rdx] (by decide +kernel) hpc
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

end ProverAsm.Runtime.Topo.PerfCores
