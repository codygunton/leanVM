module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `perf_cores`: the numbers of `cpu.max` (x86-64)

`usize::from_str` of the quota and of the period, as in `DigitsRange`.
Each theorem runs a loop from its head, at round `i0`, to one of its exits. It reads the `n` bytes at `A`, writes
nothing, and changes only the registers in its `cl`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk wLimShort := run code jumpTargets [2149, 2212,
    2161] 2149 (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .rax)), 0, 0)] [])

end

public section

/-- **The digits of the quota in `cpu.max`, at most `16`**: from directive `2149`, the counter `rax`, the counter and
`rdi` add up to `0` at the end; to `2161` past the last byte, or to
`2212` where the text is not a number. -/
theorem limShort_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rcx + reg st.data .rax = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rax = C0 + BitVec.ofNat 64 i0) (hL : C0 + BitVec.ofNat 64 n + reg st.data .rdi = 0#64)
    (hpc : st.pc = Host.addrOf (k + 2149)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rax, .rdx, .r8] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 2161) ∧ reg st'.data .rax = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 2212)))) st := by
  refine loop (fun μ s ↦ Kp [.rax, .rdx, .r8] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rcx + reg s.data .rax = A + BitVec.ofNat 64 i ∧ reg s.data .rax = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 2149)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : C0 + BitVec.ofNat 64 n + reg s.data .rdi = 0#64 := by rw [hk.regs .rdi rfl]; exact hL
  refine ro_walk hp wLimShort (by decide +kernel) [.rax, .rdx, .r8] (by decide +kernel) hpc
    [(reg s.data .rcx + reg s.data .rax, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)
  · have e := (hr .rax _ rfl).trans reg_inc
    have hC' : reg st'.data .rax = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rax + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    have hne : i + 1 ≠ n := fun h ↦ by
      subst h
      exact c1 (by rw [x]; exact hL)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rcx = reg s.data .rcx from hr .rcx _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .rax _ rfl).trans reg_inc
    have hC' : reg st'.data .rax = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rax + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (add_rcancel (c1.trans hL.symm)) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wLimLong0 := run code jumpTargets [2179, 2317, 2212] 2175 (roS [] [] [] [] [])
sym_walk wLimLong := run code jumpTargets [2175, 2212,
    2317] 2179 (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .r8)), 0, 0)] [])

end

public section

/-- **The digits of the quota in `cpu.max`, more than `16`**: from directive `2175`, the counter `r8`, the counter and
`rdi` add up to `0` at the end; to `2317` past the last byte, or to
`2212` where the text is not a number. -/
theorem limLong_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 ≤ n)
    (hB : reg st.data .rcx + reg st.data .r8 = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .r8 = C0 + BitVec.ofNat 64 i0) (hL : C0 + BitVec.ofNat 64 n + reg st.data .rdi = 0#64)
    (hpc : st.pc = Host.addrOf (k + 2175)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rax, .rdx, .r8, .r9] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 2317) ∧ reg st'.data .r8 = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 2212)))) st := by
  refine loop (fun μ s ↦ Kp [.rax, .rdx, .r8, .r9] st.data s.data ∧ ∃ i, i ≤ n ∧ μ = n - i ∧
      reg s.data .rcx + reg s.data .r8 = A + BitVec.ofNat 64 i ∧ reg s.data .r8 = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 2175)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : C0 + BitVec.ofNat 64 n + reg s.data .rdi = 0#64 := by rw [hk.regs .rdi rfl]; exact hL
  refine ro_walk hp wLimLong0 (by decide +kernel) [.rax, .rdx, .r8,
      .r9] (by decide +kernel) hpc [] trivial rfl trivial trivial
    trivial trivial ⟨fun s1 hr hc hs hk1 ↦ ?_, fun s1 hr hc hs hk1 ↦ ?_, trivial⟩
  · have c1 := hc.1
    evalb at c1
    obtain rfl : i = n := count_inj hC (add_rcancel (c1.trans hL.symm)) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk1, .inl ⟨hs, (hr .r8 _ rfl).trans hC⟩⟩)
  have c1 := hc.1
  evalb at c1
  have hin : i < n := by
    refine Nat.lt_of_le_of_ne hi fun h ↦ c1 ?_
    subst h
    rw [hC]; exact hL
  have hB : reg s1.data .rcx + reg s1.data .r8 = A + BitVec.ofNat 64 i := by
    rw [show reg s1.data .rcx = reg s.data .rcx from hr .rcx _ rfl,
      show reg s1.data .r8 = reg s.data .r8 from hr .r8 _ rfl]
    exact hB
  have hC : reg s1.data .r8 = C0 + BitVec.ofNat 64 i := (hr .r8 _ rfl).trans hC
  have hk := hk.trans hk1
  clear hr hc c1 hpc hL hk1
  refine ro_walk hp wLimLong (by decide +kernel) [.rax, .rdx, .r8, .r9] (by decide +kernel) hs
    [(reg s1.data .rcx + reg s1.data .r8, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_,
      trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)
  · have e := (hr .r8 _ rfl).trans reg_inc
    have hC' : reg st'.data .r8 = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rcx = reg s1.data .rcx from hr .rcx _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)

end

@[expose] public section

sym_walk wPerShort := run code jumpTargets [2246, 2293,
    2257] 2246 (roS [1] [] [] [((.bin .add .W64 (.reg .rax) (.reg .rbx)), 0, 0)] [])

end

public section

/-- **The digits of the period in `cpu.max`, at most `16`**: from directive `2246`, the counter `rbx`, `rdx` holds the
last count; to `2257` past the last byte, or to
`2293` where the text is not a number. -/
theorem perShort_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rax + reg st.data .rbx = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rbx = C0 + BitVec.ofNat 64 i0) (hL : reg st.data .rdx = C0 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 2246)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rbx, .rcx, .rdi] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 2257) ∧ reg st'.data .rbx = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 2293)))) st := by
  refine loop (fun μ s ↦ Kp [.rbx, .rcx, .rdi] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rax + reg s.data .rbx = A + BitVec.ofNat 64 i ∧ reg s.data .rbx = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 2246)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : reg s.data .rdx = C0 + BitVec.ofNat 64 n := by rw [hk.regs .rdx rfl]; exact hL
  refine ro_walk hp wPerShort (by decide +kernel) [.rbx, .rcx, .rdi] (by decide +kernel) hpc
    [(reg s.data .rax + reg s.data .rbx, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)
  · have e := (hr .rbx _ rfl).trans reg_inc
    have hC' : reg st'.data .rbx = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rbx + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    have hne : i + 1 ≠ n := fun h ↦ by
      subst h
      exact c1 (hL.trans x.symm)
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rax = reg s.data .rax from hr .rax _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .rbx _ rfl).trans reg_inc
    have hC' : reg st'.data .rbx = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rbx + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (c1.symm.trans hL) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wPerLong0 := run code jumpTargets [2279, 2257, 2293] 2276 (roS [] [] [] [] [])
sym_walk wPerLong := run code jumpTargets [2276, 2293,
    2257] 2279 (roS [1] [] [] [((.bin .add .W64 (.reg .r8) (.reg .r10)), 0, 0)] [])

end

public section

/-- **The digits of the period in `cpu.max`, more than `16`**: from directive `2276`, the counter `r10`, `rdi` holds
the last count; to `2257` past the last byte, or to
`2293` where the text is not a number. -/
theorem perLong_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 ≤ n)
    (hB : reg st.data .r8 + reg st.data .r10 = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .r10 = C0 + BitVec.ofNat 64 i0) (hL : reg st.data .rdi = C0 + BitVec.ofNat 64 n)
    (hpc : st.pc = Host.addrOf (k + 2276)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rax, .rcx, .rdx, .r10] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 2257) ∧ reg st'.data .r10 = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 2293)))) st := by
  refine loop (fun μ s ↦ Kp [.rax, .rcx, .rdx, .r10] st.data s.data ∧ ∃ i, i ≤ n ∧ μ = n - i ∧
      reg s.data .r8 + reg s.data .r10 = A + BitVec.ofNat 64 i ∧ reg s.data .r10 = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 2276)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : reg s.data .rdi = C0 + BitVec.ofNat 64 n := by rw [hk.regs .rdi rfl]; exact hL
  refine ro_walk hp wPerLong0 (by decide +kernel) [.rax, .rcx, .rdx,
      .r10] (by decide +kernel) hpc [] trivial rfl trivial trivial
    trivial trivial ⟨fun s1 hr hc hs hk1 ↦ ?_, fun s1 hr hc hs hk1 ↦ ?_, trivial⟩
  · have c1 := hc.1
    evalb at c1
    obtain rfl : i = n := count_inj hC (c1.symm.trans hL) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk1, .inl ⟨hs, (hr .r10 _ rfl).trans hC⟩⟩)
  have c1 := hc.1
  evalb at c1
  have hin : i < n := by
    refine Nat.lt_of_le_of_ne hi fun h ↦ c1 ?_
    subst h
    exact hL.trans hC.symm
  have hB : reg s1.data .r8 + reg s1.data .r10 = A + BitVec.ofNat 64 i := by
    rw [show reg s1.data .r8 = reg s.data .r8 from hr .r8 _ rfl,
      show reg s1.data .r10 = reg s.data .r10 from hr .r10 _ rfl]
    exact hB
  have hC : reg s1.data .r10 = C0 + BitVec.ofNat 64 i := (hr .r10 _ rfl).trans hC
  have hk := hk.trans hk1
  clear hr hc c1 hpc hL hk1
  refine ro_walk hp wPerLong (by decide +kernel) [.rax, .rcx, .rdx, .r10] (by decide +kernel) hs
    [(reg s1.data .r8 + reg s1.data .r10, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_,
      trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)
  · have e := (hr .r10 _ rfl).trans reg_inc
    have hC' : reg st'.data .r10 = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .r8 = reg s1.data .r8 from hr .r8 _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)

end

end ProverAsm.Runtime.Topo.PerfCores
