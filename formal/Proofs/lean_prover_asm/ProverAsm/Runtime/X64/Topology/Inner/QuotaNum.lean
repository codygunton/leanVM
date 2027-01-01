module

public import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupQuotaV1
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupQuotaV1
public import ProverAsm.Runtime.X64.Topology.HashSet.Values
public import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `quota_v1`'s closure: the number in the file

`str::parse::<usize>`, inlined: a sign, then the digits, `16` at most without a test for overflow. From directive `227`,
the text's address in RAX and its length in RDX, to the epilogue at `211` (`num_run`). It reads the text and writes
nothing. The value does not matter.
-/

namespace ProverAsm.Runtime.Topo.Inner.QuotaNum

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.PerfCores
open ProverAsm.Runtime.Topo.HashSet (ne64 zero64)
open ProverX64V3Clmul.Runtime.CgroupQuotaV1 (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The registers the parse changes. -/
abbrev cl : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9]

sym_walk w227 := run code jumpTargets [230, 211] 227 (roS [] [] [] [] [])
sym_walk w230 := run code jumpTargets [244, 211] 230 (roS [1] [] [] [(.reg .rcx, 0, 0)] [])
sym_walk w244 := run code jumpTargets [262, 281, 211] 244 (roS [] [] [] [] [])
sym_walk w262 := run code jumpTargets [262, 211] 262 (roS [1] [] [] [(.bin .add .W64 (.reg .rcx) (.reg .rdi), 0, 0)] [])
sym_walk w281 := run code jumpTargets [285, 211] 281 (roS [] [] [] [] [])
sym_walk w285 := run code jumpTargets [281, 211] 285 (roS [1] [] [] [(.bin .add .W64 (.reg .rcx) (.reg .r8), 0, 0)] [])

end

public section

/-- A flag's byte in a cleared register. -/
theorem setb [Kraken.Labels] {c : SBool} (env : Env) :
    ∃ b ≤ 1, (Sym.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))).eval env = BitVec.ofNat 64 b := by
  cases h : c.eval env
  · refine ⟨0, by decide, ?_⟩
    simp only [Sym.eval, h, Bool.false_eq_true, ↓reduceIte]
    decide
  · refine ⟨1, by decide, ?_⟩
    simp only [Sym.eval, h, ↓reduceIte]
    decide

section
variable [Host] {k : Nat} {st : MachineState} {A : BitVec 64} {n i0 : Nat}

/-- What the parse reaches. -/
@[expose] def Done (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  Kp cl m st.data ∧ st.pc = Host.addrOf (k + 211)

/-- **At most 16 digits**: RDI the counter, RDX and the length add up to `0`. -/
theorem short_run (hp : NativeRustcX64.Placed code k) {m : MachineData} (hk0 : Kp cl m st.data) (hn : n < 2 ^ 64)
    (hrd : Rd st.data.dmem A n) (hi : i0 < n) (hA : reg st.data .rcx = A)
    (hC : reg st.data .rdi = 0#64 + BitVec.ofNat 64 i0) (hL : 0#64 + BitVec.ofNat 64 n + reg st.data .rdx = 0#64)
    (hpc : st.pc = Host.addrOf (k + 262)) : Eventually (step1 Host.exe) (Done k m) st := by
  refine loop (fun μ s ↦ Kp [.rax, .rsi, .rdi, .r8] st.data s.data ∧ ∃ i, i < n ∧ μ = n - i ∧
      reg s.data .rdi = 0#64 + BitVec.ofNat 64 i ∧ s.pc = Host.addrOf (k + 262)) ?_ ⟨Kp.refl _, i0, hi, rfl, hC, hpc⟩
  clear hi hC hpc
  rintro μ s ⟨hk, i, hi, rfl, hC, hpc⟩
  have hA : reg s.data .rcx = A := by rw [hk.regs .rcx rfl]; exact hA
  have hB : reg s.data .rcx + reg s.data .rdi = A + BitVec.ofNat 64 i := by rw [hA, hC, BitVec.zero_add]
  have hL : 0#64 + BitVec.ofNat 64 n + reg s.data .rdx = 0#64 := by rw [hk.regs .rdx rfl]; exact hL
  refine ro_walk hp w262 (by decide +kernel) [.rax, .rsi, .rdi, .r8] (by decide +kernel) hpc
    [(reg s.data .rcx + reg s.data .rdi, 1)] ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk.mem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' _ _ hs hk' ↦ .done _ (.inl ⟨hk0.trans ((hk.trans hk').widen (by decide +kernel)), hs⟩),
      fun st' hr hc hs hk' ↦ ?_,
      fun st' _ _ hs hk' ↦ .done _ (.inl ⟨hk0.trans ((hk.trans hk').widen (by decide +kernel)), hs⟩), trivial⟩
  have e := (hr .rdi _ rfl).trans reg_inc
  have hC' : reg st'.data .rdi = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [e, roE_regs, hC, adv1]
  have c1 := hc.1
  evalb at c1
  have x : reg s.data .rdi + BitVec.ofNat 64 1 = 0#64 + BitVec.ofNat 64 (i + 1) := by rw [hC, adv1]
  have hne : i + 1 ≠ n := fun h ↦ by
    subst h
    exact c1 (by rw [x]; exact hL)
  exact .done _ (.inr ⟨n - (i + 1), by omega, hk.trans hk', i + 1, by omega, rfl, hC', hs⟩)

/-- **More digits**: R8 the counter. -/
theorem long_run (hp : NativeRustcX64.Placed code k) {m : MachineData} (hk0 : Kp cl m st.data) (hn : n < 2 ^ 64)
    (hrd : Rd st.data.dmem A n) (hi : i0 ≤ n) (hA : reg st.data .rcx = A)
    (hC : reg st.data .r8 = 0#64 + BitVec.ofNat 64 i0) (hL : 0#64 + BitVec.ofNat 64 n + reg st.data .rdx = 0#64)
    (hpc : st.pc = Host.addrOf (k + 281)) : Eventually (step1 Host.exe) (Done k m) st := by
  refine loop (fun μ s ↦ Kp cl m s.data ∧ s.data.dmem = st.data.dmem ∧ reg s.data .rcx = A ∧
      reg s.data .rdx = reg st.data .rdx ∧ ∃ i, i ≤ n ∧ μ = n - i ∧
      reg s.data .r8 = 0#64 + BitVec.ofNat 64 i ∧ s.pc = Host.addrOf (k + 281)) ?_
    ⟨hk0, rfl, hA, rfl, i0, hi, rfl, hC, hpc⟩
  clear hi hC hpc hA
  rintro μ s ⟨hk, hmem, hA, hD, i, hi, rfl, hC, hpc⟩
  rw [← hD] at hL
  refine ro_walk hp w281 (by decide +kernel) [.rax] (by decide +kernel) hpc [] trivial rfl trivial trivial trivial
    trivial ⟨fun s1 _ _ hs hk1 ↦ .done _ (.inl ⟨hk.trans (hk1.widen (by decide +kernel)), hs⟩),
      fun s1 hr hc hs hk1 ↦ ?_, trivial⟩
  have c1 := hc.1
  evalb at c1
  have hin : i < n := by
    refine Nat.lt_of_le_of_ne hi fun h ↦ c1 ?_
    subst h
    rw [hC]
    exact hL
  have hA1 : reg s1.data .rcx = A := by rw [hk1.regs .rcx rfl]; exact hA
  have hC1 : reg s1.data .r8 = 0#64 + BitVec.ofNat 64 i := by rw [hk1.regs .r8 rfl]; exact hC
  have hD1 : reg s1.data .rdx = reg st.data .rdx := by rw [hk1.regs .rdx rfl]; exact hD
  have hB : reg s1.data .rcx + reg s1.data .r8 = A + BitVec.ofNat 64 i := by rw [hA1, hC1, BitVec.zero_add]
  have hk2 := hk.trans (hk1.widen (cl' := cl) (by decide +kernel))
  refine ro_walk hp w285 (by decide +kernel) cl (by decide +kernel) hs [(reg s1.data .rcx + reg s1.data .r8, 1)]
    ⟨rfl, trivial⟩ rfl
    ⟨by rw [hB, hk1.mem, hmem]; exact hrd.sub (by omega) (by omega), trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' _ _ hs' hk' ↦ .done _ (.inl ⟨hk2.trans hk', hs'⟩),
      fun st' _ _ hs' hk' ↦ .done _ (.inl ⟨hk2.trans hk', hs'⟩),
      fun st' hr' _ hs' hk' ↦ ?_, fun st' _ _ hs' hk' ↦ .done _ (.inl ⟨hk2.trans hk', hs'⟩), trivial⟩
  have e := (hr' .r8 _ rfl).trans reg_inc
  exact .done _ (.inr ⟨n - (i + 1), by omega, hk2.trans hk', by rw [hk'.mem, hk1.mem, hmem],
    (hr' .rcx _ rfl).trans hA1, (hr' .rdx _ rfl).trans hD1, i + 1, by omega, rfl,
    by rw [e, roE_regs, hC1, adv1], hs'⟩)

/-- From the first digit or sign. -/
theorem sign_run (hp : NativeRustcX64.Placed code k) {m : MachineData} (hk0 : Kp cl m st.data)
    (hrd : Rd st.data.dmem (reg st.data .rcx) (reg st.data .rdx).toNat) (hpos : 0 < (reg st.data .rdx).toNat)
    (hpc : st.pc = Host.addrOf (k + 244)) : Eventually (step1 Host.exe) (Done k m) st := by
  have hn64 := (reg st.data .rdx).isLt
  generalize hN : (reg st.data .rdx).toNat = n at hrd hpos hn64
  have key : ∀ s1 : MachineState, Kp cl st.data s1.data → ∀ c : SBool,
      reg s1.data .rcx = (Sym.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))) (.reg .rcx)).eval
        (roE st.data []) →
      reg s1.data .rdx = (Sym.un .neg .W64 (.bin .add .W64 (.un .neg .W64 (.bin .merge .W8 (.lit 0)
        (.ite c (.lit 1) (.lit 0)))) (.reg .rdx))).eval (roE st.data []) →
      ∃ b ≤ 1, Rd s1.data.dmem (reg s1.data .rcx) (n - b) ∧
        0#64 + BitVec.ofNat 64 (n - b) + reg s1.data .rdx = 0#64 ∧
        ((Sym.bin .sub .W64 (.reg .rdx) (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0)))).eval
          (roE st.data [])).toNat = n - b := by
    intro s1 hk c e1 e2
    obtain ⟨b, hb, eb⟩ := setb (c := c) (roE st.data [])
    have x0 : (reg st.data .rdx - BitVec.ofNat 64 b).toNat = n - b := by
      rw [nsub (by rw [nlit (by omega)]; omega), nlit (by omega), hN]
    refine ⟨b, hb, ?_, ?_, ?_⟩
    · rw [e1, Sym.eval, eb]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, roE_regs]
      rw [hk.mem, BitVec.add_comm]
      exact hrd.sub (by omega) (by omega)
    · rw [e2]
      simp only [Sym.eval] at eb ⊢
      rw [eb]
      simp only [BinOp.apply, UnOp.apply, low_W64, ext_W64, roE_regs]
      rw [BitVec.zero_add, ← x0, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.sub_eq_add_neg,
        BitVec.add_comm (reg st.data .rdx), BitVec.add_right_neg]
    · rw [Sym.eval, eb]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, roE_regs]
      exact x0
  refine ro_walk hp w244 (by decide +kernel) cl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial trivial
    ⟨fun s1 hr hc hs hk ↦ ?_, fun s1 _ _ hs hk ↦ .done _ ⟨hk0.trans hk, hs⟩, fun s1 hr hc hs hk ↦ ?_, trivial⟩
  · obtain ⟨b, hb, h1, h2, -⟩ := key s1 hk _ (hr .rcx _ rfl) (hr .rdx _ rfl)
    exact long_run hp (hk0.trans hk) (i0 := 0) (by omega) h1 (Nat.zero_le _) rfl (hr .r8 _ rfl) h2 hs
  · obtain ⟨b, hb, h1, h2, h4⟩ := key s1 hk _ (hr .rcx _ rfl) (hr .rdx _ rfl)
    exact short_run hp (hk0.trans hk) (i0 := 0) (by omega) h1
      (Nat.pos_of_ne_zero fun h ↦ ne64 hc.1 (BitVec.eq_of_toNat_eq (h4.trans h))) rfl (hr .rdi _ rfl) h2 hs

/-- **The number**, from its text at RAX, RDX bytes. -/
theorem num_run (hp : NativeRustcX64.Placed code k) (hrd : Rd st.data.dmem (reg st.data .rax) (reg st.data .rdx).toNat)
    (hpc : st.pc = Host.addrOf (k + 227)) : Eventually (step1 Host.exe) (Done k st.data) st := by
  refine ro_walk hp w227 (by decide +kernel) cl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial trivial
    ⟨fun s1 _ _ hs hk ↦ .done _ ⟨hk, hs⟩, fun s1 hr hc hs hk ↦ ?_, trivial⟩
  have e1 : reg s1.data .rcx = reg st.data .rax := hr .rcx _ rfl
  have e2 : reg s1.data .rdx = reg st.data .rdx := hr .rdx _ rfl
  have hpos : 0 < (reg st.data .rdx).toNat := Nat.pos_of_ne_zero fun h ↦ ne64 hc.1 (BitVec.eq_of_toNat_eq h)
  have hrd1 : Rd s1.data.dmem (reg s1.data .rcx) (reg s1.data .rdx).toNat := by rw [e1, e2, hk.mem]; exact hrd
  have next : ∀ s2 : MachineState, reg s2.data .rcx = reg s1.data .rcx → reg s2.data .rdx = reg s1.data .rdx →
      s2.pc = Host.addrOf (k + 244) → Kp cl s1.data s2.data → Eventually (step1 Host.exe) (Done k st.data) s2 :=
    fun s2 h1 h2 h3 h4 ↦ sign_run hp (hk.trans h4) (by rw [h1, h2, h4.mem]; exact hrd1) (by rw [h2, e2]; exact hpos) h3
  exact ro_walk hp w230 (by decide +kernel) cl (by decide +kernel) hs [(reg s1.data .rcx, 1)] ⟨rfl, trivial⟩ rfl
    ⟨hrd1.take (by rw [e2]; exact hpos), trivial⟩ trivial trivial ⟨alias0 rfl, trivial⟩
    ⟨fun s2 hr2 _ hs2 hk2 ↦ next s2 (hr2 .rcx _ rfl) (hr2 .rdx _ rfl) hs2 hk2,
      fun s2 _ _ hs2 hk2 ↦ .done _ ⟨hk.trans hk2, hs2⟩, fun s2 _ _ hs2 hk2 ↦ .done _ ⟨hk.trans hk2, hs2⟩,
      fun s2 hr2 _ hs2 hk2 ↦ next s2 (hr2 .rcx _ rfl) (hr2 .rdx _ rfl) hs2 hk2, trivial⟩

end

end

end ProverAsm.Runtime.Topo.Inner.QuotaNum
