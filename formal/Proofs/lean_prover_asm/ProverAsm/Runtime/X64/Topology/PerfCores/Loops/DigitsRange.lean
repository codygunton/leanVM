module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `perf_cores`: the numbers of a CPU range (x86-64)

`usize::from_str` of the two ends of a range `lo-hi`: a number of at most `16` digits is read without an overflow
test, a longer one with it.
Each theorem runs a loop from its head, at round `i0`, to one of its exits. It reads the `n` bytes at `A`, writes
nothing, and changes only the registers in its `cl`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk wLoShort := run code jumpTargets [1099, 1333,
    1112] 1099 (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .rax)), 0, 0)] [])

end

public section

/-- **The digits of the first CPU of a range, at most `16`**: from directive `1099`, the counter `rax`, the counter
and `r10` add up to `0` at the end; to `1112` past the last byte, or to
`1333` where the text is not a number. -/
theorem loShort_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .rcx + reg st.data .rax = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rax = C0 + BitVec.ofNat 64 i0) (hL : C0 + BitVec.ofNat 64 n + reg st.data .r10 = 0#64)
    (hpc : st.pc = Host.addrOf (k + 1099)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rax, .rdx, .rbp, .r11] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 1112) ∧ reg st'.data .rax = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 1333)))) st := by
  refine loop (fun μ s ↦ Kp [.rax, .rdx, .rbp, .r11] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rcx + reg s.data .rax = A + BitVec.ofNat 64 i ∧ reg s.data .rax = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 1099)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : C0 + BitVec.ofNat 64 n + reg s.data .r10 = 0#64 := by rw [hk.regs .r10 rfl]; exact hL
  refine ro_walk hp wLoShort (by decide +kernel) [.rax, .rdx, .rbp, .r11] (by decide +kernel) hpc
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

sym_walk wLoLong0 := run code jumpTargets [1122, 1139, 1333] 1118 (roS [] [] [] [] [])
sym_walk wLoLong := run code jumpTargets [1118, 1333,
    1139] 1122 (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .r11)), 0, 0)] [])

end

public section

/-- **The digits of the first CPU of a range, more than `16`**: from directive `1118`, the counter `r11`, the counter
and `r10` add up to `0` at the end; to `1139` past the last byte, or to
`1333` where the text is not a number. -/
theorem loLong_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 ≤ n)
    (hB : reg st.data .rcx + reg st.data .r11 = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .r11 = C0 + BitVec.ofNat 64 i0) (hL : C0 + BitVec.ofNat 64 n + reg st.data .r10 = 0#64)
    (hpc : st.pc = Host.addrOf (k + 1118)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rax, .rdx, .rbp, .r11] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 1139) ∧ reg st'.data .r11 = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 1333)))) st := by
  refine loop (fun μ s ↦ Kp [.rax, .rdx, .rbp, .r11] st.data s.data ∧ ∃ i, i ≤ n ∧ μ = n - i ∧
      reg s.data .rcx + reg s.data .r11 = A + BitVec.ofNat 64 i ∧ reg s.data .r11 = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 1118)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : C0 + BitVec.ofNat 64 n + reg s.data .r10 = 0#64 := by rw [hk.regs .r10 rfl]; exact hL
  refine ro_walk hp wLoLong0 (by decide +kernel) [.rax, .rdx, .rbp,
      .r11] (by decide +kernel) hpc [] trivial rfl trivial trivial
    trivial trivial ⟨fun s1 hr hc hs hk1 ↦ ?_, fun s1 hr hc hs hk1 ↦ ?_, trivial⟩
  · have c1 := hc.1
    evalb at c1
    obtain rfl : i = n := count_inj hC (add_rcancel (c1.trans hL.symm)) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk1, .inl ⟨hs, (hr .r11 _ rfl).trans hC⟩⟩)
  have c1 := hc.1
  evalb at c1
  have hin : i < n := by
    refine Nat.lt_of_le_of_ne hi fun h ↦ c1 ?_
    subst h
    rw [hC]; exact hL
  have hB : reg s1.data .rcx + reg s1.data .r11 = A + BitVec.ofNat 64 i := by
    rw [show reg s1.data .rcx = reg s.data .rcx from hr .rcx _ rfl,
      show reg s1.data .r11 = reg s.data .r11 from hr .r11 _ rfl]
    exact hB
  have hC : reg s1.data .r11 = C0 + BitVec.ofNat 64 i := (hr .r11 _ rfl).trans hC
  have hk := hk.trans hk1
  clear hr hc c1 hpc hL hk1
  refine ro_walk hp wLoLong (by decide +kernel) [.rax, .rdx, .rbp, .r11] (by decide +kernel) hs
    [(reg s1.data .rcx + reg s1.data .r11, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_,
      trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)
  · have e := (hr .r11 _ rfl).trans reg_inc
    have hC' : reg st'.data .r11 = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .rcx = reg s1.data .rcx from hr .rcx _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)

end

@[expose] public section

sym_walk wHiShort := run code jumpTargets [1169, 1333,
    1182] 1169 (roS [1] [] [] [((.bin .add .W64 (.reg .r9) (.reg .rax)), 0, 0)] [])

end

public section

/-- **The digits of the last CPU of a range, at most `16`**: from directive `1169`, the counter `rax`, the counter and
`r8` add up to `0` at the end; to `1182` past the last byte, or to
`1333` where the text is not a number. -/
theorem hiShort_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 < n)
    (hB : reg st.data .r9 + reg st.data .rax = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rax = C0 + BitVec.ofNat 64 i0) (hL : C0 + BitVec.ofNat 64 n + reg st.data .r8 = 0#64)
    (hpc : st.pc = Host.addrOf (k + 1169)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rax, .rcx, .rdx, .r13] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 1182) ∧ reg st'.data .rax = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 1333)))) st := by
  refine loop (fun μ s ↦ Kp [.rax, .rcx, .rdx, .r13] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .r9 + reg s.data .rax = A + BitVec.ofNat 64 i ∧ reg s.data .rax = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 1169)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : C0 + BitVec.ofNat 64 n + reg s.data .r8 = 0#64 := by rw [hk.regs .r8 rfl]; exact hL
  refine ro_walk hp wHiShort (by decide +kernel) [.rax, .rcx, .rdx, .r13] (by decide +kernel) hpc
    [(reg s.data .r9 + reg s.data .rax, 1)] ⟨rfl, trivial⟩ rfl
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
    rw [show reg st'.data .r9 = reg s.data .r9 from hr .r9 _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · have e := (hr .rax _ rfl).trans reg_inc
    have hC' : reg st'.data .rax = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    have c1 := hc.1
    evalb at c1
    have x : reg s.data .rax + BitVec.ofNat 64 1 = C0 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
    obtain rfl : i + 1 = n := count_inj x (add_rcancel (c1.trans hL.symm)) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk', .inl ⟨hs, hC'⟩⟩)

end

@[expose] public section

sym_walk wHiLong0 := run code jumpTargets [1192, 1209, 1333] 1188 (roS [] [] [] [] [])
sym_walk wHiLong := run code jumpTargets [1188, 1333,
    1209] 1192 (roS [1] [] [] [((.bin .add .W64 (.reg .r9) (.reg .rcx)), 0, 0)] [])

end

public section

/-- **The digits of the last CPU of a range, more than `16`**: from directive `1188`, the counter `rcx`, the counter
and `r8` add up to `0` at the end; to `1209` past the last byte, or to
`1333` where the text is not a number. -/
theorem hiLong_run [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {st : MachineState} {A C0 : BitVec 64} {n i0 : Nat}
    (hn : n < 2 ^ 64) (hrd : Rd st.data.dmem A n) (hi : i0 ≤ n)
    (hB : reg st.data .r9 + reg st.data .rcx = A + BitVec.ofNat 64 i0)
    (hC : reg st.data .rcx = C0 + BitVec.ofNat 64 i0) (hL : C0 + BitVec.ofNat 64 n + reg st.data .r8 = 0#64)
    (hpc : st.pc = Host.addrOf (k + 1188)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rax, .rcx, .rdx, .r13] st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 1209) ∧ reg st'.data .rcx = C0 + BitVec.ofNat 64 n) ∨
        (st'.pc = Host.addrOf (k + 1333)))) st := by
  refine loop (fun μ s ↦ Kp [.rax, .rcx, .rdx, .r13] st.data s.data ∧ ∃ i, i ≤ n ∧ μ = n - i ∧
      reg s.data .r9 + reg s.data .rcx = A + BitVec.ofNat 64 i ∧ reg s.data .rcx = C0 + BitVec.ofNat 64 i ∧
      s.pc = Host.addrOf (k + 1188)) ?_ ⟨Kp.refl _, i0, hi, rfl, hB, hC, hpc⟩
  clear hi hB hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hB, hC, hpc⟩
  have hL : C0 + BitVec.ofNat 64 n + reg s.data .r8 = 0#64 := by rw [hk.regs .r8 rfl]; exact hL
  refine ro_walk hp wHiLong0 (by decide +kernel) [.rax, .rcx, .rdx,
      .r13] (by decide +kernel) hpc [] trivial rfl trivial trivial
    trivial trivial ⟨fun s1 hr hc hs hk1 ↦ ?_, fun s1 hr hc hs hk1 ↦ ?_, trivial⟩
  · have c1 := hc.1
    evalb at c1
    obtain rfl : i = n := count_inj hC (add_rcancel (c1.trans hL.symm)) (by omega) hn
    exact .done _ (.inl ⟨hk.trans hk1, .inl ⟨hs, (hr .rcx _ rfl).trans hC⟩⟩)
  have c1 := hc.1
  evalb at c1
  have hin : i < n := by
    refine Nat.lt_of_le_of_ne hi fun h ↦ c1 ?_
    subst h
    rw [hC]; exact hL
  have hB : reg s1.data .r9 + reg s1.data .rcx = A + BitVec.ofNat 64 i := by
    rw [show reg s1.data .r9 = reg s.data .r9 from hr .r9 _ rfl,
      show reg s1.data .rcx = reg s.data .rcx from hr .rcx _ rfl]
    exact hB
  have hC : reg s1.data .rcx = C0 + BitVec.ofNat 64 i := (hr .rcx _ rfl).trans hC
  have hk := hk.trans hk1
  clear hr hc c1 hpc hL hk1
  refine ro_walk hp wHiLong (by decide +kernel) [.rax, .rcx, .rdx, .r13] (by decide +kernel) hs
    [(reg s1.data .r9 + reg s1.data .rcx, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_, fun st' hr hc hs hk' ↦ ?_,
      trivial⟩
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)
  · have e := (hr .rcx _ rfl).trans reg_inc
    have hC' : reg st'.data .rcx = C0 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
    refine .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, ?_, hC', hs⟩)
    rw [show reg st'.data .r9 = reg s1.data .r9 from hr .r9 _ rfl, e, roE_regs, ← BitVec.add_assoc, hB, adv1]
  · exact .done _ (.inl ⟨hk.trans hk', .inr hs⟩)

end

end ProverAsm.Runtime.Topo.PerfCores
