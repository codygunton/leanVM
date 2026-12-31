module

public import ProverAsm.Runtime.X64.Topology.HashSet.Values
public import ProverAsm.Runtime.X64.Topology.PerfCores.Loops.DigitsRange

/-!
# `perf_cores`: the two numbers of a range of CPUs (x86-64)

`str::parse::<usize>`, inlined twice: a sign, then the digits, `16` at most without a test for overflow. The value does
not matter. `first_run` is directives `1067` to `1139`, `last_run` `1139` to `1209`; both go to `1333` on an error.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime.Topo.HashSet (ne64)
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk wFirst0 := run code jumpTargets [1073, 1075, 1333] 1067 (roS [] [] [] [] [])

sym_walk wFirst := run code jumpTargets [1099, 1118, 1139, 1333] 1067 (roS [1] [] [] [((.reg .rcx), 0, 0)] [])

sym_walk wFirstJ := run code jumpTargets [1139] 1112 (roS [] [] [] [] [])

sym_walk wLast0 := run code jumpTargets [1144, 1146, 1333] 1139 (roS [] [] [] [] [])

sym_walk wLast := run code jumpTargets [1169, 1188, 1209, 1333] 1139 (roS [1] [] [] [((.reg .r9), 0, 0)] [])

sym_walk wLastJ := run code jumpTargets [1209] 1182 (roS [] [] [] [] [])

/-- The registers `first_run` changes. -/
abbrev firstCl : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rbp, .r10, .r11]

/-- The registers `last_run` changes. -/
abbrev lastCl : List Reg64 := [.rax, .rcx, .rdx, .r8, .r9, .r13]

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
variable [Host] {k : Nat} {st : MachineState}

/-- **The first number of a range**, from directive `1067`: the `r10` bytes at `rcx`, a sign allowed; to `1139`, or to
    `1333` for an
error. -/
theorem first_run (hp : NativeRustcX64.Placed code k) {n : Nat} (hrd : Rd st.data.dmem (reg st.data .rcx) n)
    (hn : (reg st.data .r10).toNat = n) (hpc : st.pc = Host.addrOf (k + 1067)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp firstCl st.data st'.data ∧ (st'.pc = Host.addrOf (k + 1333) ∨
      (st'.pc = Host.addrOf (k + 1139) ∧ reg st'.data .rbx = reg st.data .rax))) st := by
  have hn64 := (reg st.data .r10).isLt
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · -- An empty number: the first byte is not read.
    refine ro_walk hp wFirst0 (by decide +kernel) firstCl (by decide +kernel) hpc [] trivial rfl trivial trivial
        trivial trivial
      ⟨fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ .done _ ⟨hk, .inl hs⟩, fun s1 hr hc hs hk ↦ ?_, trivial⟩
    · have c1 := of_decide_eq_true (eq64.symm.trans hc.1)
      have c2 := congrArg BitVec.toNat c1
      rw [show ((Sym.reg .r10).eval (roE st.data [])).toNat = 0 from hn] at c2
      exact absurd (show 0 = 1 from c2) (by decide)
    · have c1 := ne64 hc.1
      exact absurd (BitVec.eq_of_toNat_eq hn) c1
  refine ro_walk hp wFirst (by decide +kernel) firstCl (by decide +kernel) hpc [(reg st.data .rcx, 1)]
    ⟨rfl, trivial⟩ rfl ⟨hrd.take hpos, trivial⟩ trivial trivial ⟨alias0 rfl, trivial⟩ ?_
  have key : ∀ s1 : MachineState, Kp firstCl st.data s1.data → ∀ c : SBool,
      reg s1.data .rcx = (Sym.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))) (.reg .rcx)).eval
        (roE st.data [(reg st.data .rcx, 1)]) →
      reg s1.data .r10 = (Sym.un .neg .W64 (.bin .add .W64 (.un .neg .W64 (.bin .merge .W8 (.lit 0)
        (.ite c (.lit 1) (.lit 0)))) (.reg .r10))).eval (roE st.data [(reg st.data .rcx, 1)]) →
      ∃ b ≤ 1, Rd s1.data.dmem (reg s1.data .rcx) (n - b) ∧
        0#64 + BitVec.ofNat 64 (n - b) + reg s1.data .r10 = 0#64 ∧
        ((Sym.bin .sub .W64 (.reg .r10) (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0)))).eval
          (roE st.data [(reg st.data .rcx, 1)])).toNat = n - b := by
    intro s1 hk c e1 e2
    obtain ⟨b, hb, eb⟩ := setb (c := c) (roE st.data [(reg st.data .rcx, 1)])
    have x0 : (reg st.data .r10 - BitVec.ofNat 64 b).toNat = n - b := by
      rw [nsub (by rw [nlit (by omega)]; omega), nlit (by omega), hn]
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
        BitVec.add_comm (reg st.data .r10), BitVec.add_right_neg]
    · rw [Sym.eval, eb]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, roE_regs]
      exact x0
  have long : ∀ s1 : MachineState, Kp firstCl st.data s1.data → s1.pc = Host.addrOf (k + 1118) → reg s1.data .r11 =
      0#64 →
      reg s1.data .rbx = reg st.data .rax → (∃ b ≤ 1, Rd s1.data.dmem (reg s1.data .rcx) (n - b) ∧
        0#64 + BitVec.ofNat 64 (n - b) + reg s1.data .r10 = 0#64) →
      Eventually (step1 Host.exe) (fun st' ↦ Kp firstCl st.data st'.data ∧ (st'.pc = Host.addrOf (k + 1333) ∨
        (st'.pc = Host.addrOf (k + 1139) ∧ reg st'.data .rbx = reg st.data .rax))) s1 := by
    rintro s1 hk hs h0 hx ⟨b, hb, h1, h2⟩
    refine (loLong_run hp (A := reg s1.data .rcx) (C0 := 0#64) (n := n - b) (i0 := 0) (by omega) h1 (Nat.zero_le _)
      (by rw [h0]) (by rw [h0]; rfl) h2 hs).mono fun s2 ⟨hk2, h3⟩ ↦ ⟨hk.trans (hk2.widen (by decide +kernel)), ?_⟩
    rcases h3 with ⟨h3, -⟩ | h3
    · exact .inr ⟨h3, (hk2.regs .rbx rfl).trans hx⟩
    · exact .inl h3
  have short : ∀ s1 : MachineState, Kp firstCl st.data s1.data → s1.pc = Host.addrOf (k + 1099) → reg s1.data .rax =
      0#64 →
      reg s1.data .rbx = reg st.data .rax → (∃ b ≤ 1, 0 < n - b ∧ Rd s1.data.dmem (reg s1.data .rcx) (n - b) ∧
        0#64 + BitVec.ofNat 64 (n - b) + reg s1.data .r10 = 0#64) →
      Eventually (step1 Host.exe) (fun st' ↦ Kp firstCl st.data st'.data ∧ (st'.pc = Host.addrOf (k + 1333) ∨
        (st'.pc = Host.addrOf (k + 1139) ∧ reg st'.data .rbx = reg st.data .rax))) s1 := by
    rintro s1 hk hs h0 hx ⟨b, hb, hb0, h1, h2⟩
    refine Eventually.bind (loShort_run hp (A := reg s1.data .rcx) (C0 := 0#64) (n := n - b) (i0 := 0) (by omega) h1
      hb0 (by rw [h0]) (by rw [h0]; rfl) h2 hs) fun s2 ⟨hk2, h3⟩ ↦ ?_
    have hk3 := hk.trans (hk2.widen (cl' := firstCl) (by decide +kernel))
    rcases h3 with ⟨h3, -⟩ | h3
    · exact ro_walk hp wFirstJ (by decide +kernel) firstCl (by decide +kernel) h3 [] trivial rfl trivial trivial
          trivial trivial
        ⟨fun s3 hr _ hs3 hk4 ↦ .done _ ⟨hk3.trans hk4, .inr ⟨hs3, (hr .rbx _ rfl).trans ((hk2.regs .rbx rfl).trans
            hx)⟩⟩, trivial⟩
    · exact .done _ ⟨hk3, .inl h3⟩
  have err : ∀ s1 : MachineState, Kp firstCl st.data s1.data → s1.pc = Host.addrOf (k + 1333) →
      Eventually (step1 Host.exe) (fun st' ↦ Kp firstCl st.data st'.data ∧ (st'.pc = Host.addrOf (k + 1333) ∨
        (st'.pc = Host.addrOf (k + 1139) ∧ reg st'.data .rbx = reg st.data .rax))) s1 := fun s1 hk hs ↦ .done _ ⟨hk,
            .inl hs⟩
  refine ⟨fun s1 _ _ hs hk ↦ err s1 hk hs, fun s1 _ _ hs hk ↦ err s1 hk hs, fun s1 hr hc hs hk ↦ ?_,
    fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ ?_, fun s1 _ _ hs hk ↦ err s1 hk hs, fun s1 hr hc hs hk ↦ ?_,
    fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ ?_, trivial⟩
  · obtain ⟨b, h1, h2, h3, -⟩ := key s1 hk _ (hr .rcx _ rfl) (hr .r10 _ rfl)
    exact long s1 hk hs (hr .r11 _ rfl) (hr .rbx _ rfl) ⟨b, h1, h2, h3⟩
  · exact .done _ ⟨hk, .inr ⟨hs, hr .rbx _ rfl⟩⟩
  · obtain ⟨b, h1, h2, h3, h4⟩ := key s1 hk _ (hr .rcx _ rfl) (hr .r10 _ rfl)
    exact short s1 hk hs (hr .rax _ rfl) (hr .rbx _ rfl)
      ⟨b, h1, Nat.pos_of_ne_zero fun h ↦ ne64 hc.1 (BitVec.eq_of_toNat_eq (h4.trans h)), h2, h3⟩
  · obtain ⟨b, h1, h2, h3, -⟩ := key s1 hk _ (hr .rcx _ rfl) (hr .r10 _ rfl)
    exact long s1 hk hs (hr .r11 _ rfl) (hr .rbx _ rfl) ⟨b, h1, h2, h3⟩
  · exact .done _ ⟨hk, .inr ⟨hs, hr .rbx _ rfl⟩⟩
  · obtain ⟨b, h1, h2, h3, h4⟩ := key s1 hk _ (hr .rcx _ rfl) (hr .r10 _ rfl)
    exact short s1 hk hs (hr .rax _ rfl) (hr .rbx _ rfl)
      ⟨b, h1, Nat.pos_of_ne_zero fun h ↦ ne64 hc.1 (BitVec.eq_of_toNat_eq (h4.trans h)), h2, h3⟩

/-- **The last number of a range**, from directive `1139`: the `r8` bytes at `r9`, a sign allowed; to `1209`, or to
    `1333` for an
error. -/
theorem last_run (hp : NativeRustcX64.Placed code k) {n : Nat} (hrd : Rd st.data.dmem (reg st.data .r9) n)
    (hn : (reg st.data .r8).toNat = n) (hpc : st.pc = Host.addrOf (k + 1139)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp lastCl st.data st'.data ∧ (st'.pc = Host.addrOf (k + 1333) ∨
      st'.pc = Host.addrOf (k + 1209))) st := by
  have hn64 := (reg st.data .r8).isLt
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · -- An empty number: the first byte is not read.
    refine ro_walk hp wLast0 (by decide +kernel) lastCl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial
        trivial
      ⟨fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ .done _ ⟨hk, .inl hs⟩, fun s1 hr hc hs hk ↦ ?_, trivial⟩
    · have c1 := of_decide_eq_true (eq64.symm.trans hc.1)
      have c2 := congrArg BitVec.toNat c1
      rw [show ((Sym.reg .r8).eval (roE st.data [])).toNat = 0 from hn] at c2
      exact absurd (show 0 = 1 from c2) (by decide)
    · have c1 := ne64 hc.1
      exact absurd (BitVec.eq_of_toNat_eq hn) c1
  refine ro_walk hp wLast (by decide +kernel) lastCl (by decide +kernel) hpc [(reg st.data .r9, 1)]
    ⟨rfl, trivial⟩ rfl ⟨hrd.take hpos, trivial⟩ trivial trivial ⟨alias0 rfl, trivial⟩ ?_
  have key : ∀ s1 : MachineState, Kp lastCl st.data s1.data → ∀ c : SBool,
      reg s1.data .r9 = (Sym.bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))) (.reg .r9)).eval
        (roE st.data [(reg st.data .r9, 1)]) →
      reg s1.data .r8 = (Sym.un .neg .W64 (.bin .add .W64 (.un .neg .W64 (.bin .merge .W8 (.lit 0)
        (.ite c (.lit 1) (.lit 0)))) (.reg .r8))).eval (roE st.data [(reg st.data .r9, 1)]) →
      ∃ b ≤ 1, Rd s1.data.dmem (reg s1.data .r9) (n - b) ∧
        0#64 + BitVec.ofNat 64 (n - b) + reg s1.data .r8 = 0#64 ∧
        ((Sym.bin .sub .W64 (.reg .r8) (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0)))).eval
          (roE st.data [(reg st.data .r9, 1)])).toNat = n - b := by
    intro s1 hk c e1 e2
    obtain ⟨b, hb, eb⟩ := setb (c := c) (roE st.data [(reg st.data .r9, 1)])
    have x0 : (reg st.data .r8 - BitVec.ofNat 64 b).toNat = n - b := by
      rw [nsub (by rw [nlit (by omega)]; omega), nlit (by omega), hn]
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
        BitVec.add_comm (reg st.data .r8), BitVec.add_right_neg]
    · rw [Sym.eval, eb]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, roE_regs]
      exact x0
  have long : ∀ s1 : MachineState, Kp lastCl st.data s1.data → s1.pc = Host.addrOf (k + 1188) → reg s1.data .rcx =
      0#64 →
      True → (∃ b ≤ 1, Rd s1.data.dmem (reg s1.data .r9) (n - b) ∧
        0#64 + BitVec.ofNat 64 (n - b) + reg s1.data .r8 = 0#64) →
      Eventually (step1 Host.exe) (fun st' ↦ Kp lastCl st.data st'.data ∧ (st'.pc = Host.addrOf (k + 1333) ∨
        st'.pc = Host.addrOf (k + 1209))) s1 := by
    rintro s1 hk hs h0 hx ⟨b, hb, h1, h2⟩
    refine (hiLong_run hp (A := reg s1.data .r9) (C0 := 0#64) (n := n - b) (i0 := 0) (by omega) h1 (Nat.zero_le _)
      (by rw [h0]) (by rw [h0]; rfl) h2 hs).mono fun s2 ⟨hk2, h3⟩ ↦ ⟨hk.trans (hk2.widen (by decide +kernel)), ?_⟩
    rcases h3 with ⟨h3, -⟩ | h3
    · exact .inr h3
    · exact .inl h3
  have short : ∀ s1 : MachineState, Kp lastCl st.data s1.data → s1.pc = Host.addrOf (k + 1169) → reg s1.data .rax =
      0#64 →
      True → (∃ b ≤ 1, 0 < n - b ∧ Rd s1.data.dmem (reg s1.data .r9) (n - b) ∧
        0#64 + BitVec.ofNat 64 (n - b) + reg s1.data .r8 = 0#64) →
      Eventually (step1 Host.exe) (fun st' ↦ Kp lastCl st.data st'.data ∧ (st'.pc = Host.addrOf (k + 1333) ∨
        st'.pc = Host.addrOf (k + 1209))) s1 := by
    rintro s1 hk hs h0 hx ⟨b, hb, hb0, h1, h2⟩
    refine Eventually.bind (hiShort_run hp (A := reg s1.data .r9) (C0 := 0#64) (n := n - b) (i0 := 0) (by omega) h1
      hb0 (by rw [h0]) (by rw [h0]; rfl) h2 hs) fun s2 ⟨hk2, h3⟩ ↦ ?_
    have hk3 := hk.trans (hk2.widen (cl' := lastCl) (by decide +kernel))
    rcases h3 with ⟨h3, -⟩ | h3
    · exact ro_walk hp wLastJ (by decide +kernel) lastCl (by decide +kernel) h3 [] trivial rfl trivial trivial trivial
          trivial
        ⟨fun s3 hr _ hs3 hk4 ↦ .done _ ⟨hk3.trans hk4, .inr hs3⟩, trivial⟩
    · exact .done _ ⟨hk3, .inl h3⟩
  have err : ∀ s1 : MachineState, Kp lastCl st.data s1.data → s1.pc = Host.addrOf (k + 1333) →
      Eventually (step1 Host.exe) (fun st' ↦ Kp lastCl st.data st'.data ∧ (st'.pc = Host.addrOf (k + 1333) ∨
        st'.pc = Host.addrOf (k + 1209))) s1 := fun s1 hk hs ↦ .done _ ⟨hk, .inl hs⟩
  refine ⟨fun s1 _ _ hs hk ↦ err s1 hk hs, fun s1 _ _ hs hk ↦ err s1 hk hs, fun s1 hr hc hs hk ↦ ?_,
    fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ ?_, fun s1 _ _ hs hk ↦ err s1 hk hs, fun s1 hr hc hs hk ↦ ?_,
    fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ ?_, trivial⟩
  · obtain ⟨b, h1, h2, h3, -⟩ := key s1 hk _ (hr .r9 _ rfl) (hr .r8 _ rfl)
    exact long s1 hk hs (hr .rcx _ rfl) trivial ⟨b, h1, h2, h3⟩
  · exact .done _ ⟨hk, .inr hs⟩
  · obtain ⟨b, h1, h2, h3, h4⟩ := key s1 hk _ (hr .r9 _ rfl) (hr .r8 _ rfl)
    exact short s1 hk hs (hr .rax _ rfl) trivial
      ⟨b, h1, Nat.pos_of_ne_zero fun h ↦ ne64 hc.1 (BitVec.eq_of_toNat_eq (h4.trans h)), h2, h3⟩
  · obtain ⟨b, h1, h2, h3, -⟩ := key s1 hk _ (hr .r9 _ rfl) (hr .r8 _ rfl)
    exact long s1 hk hs (hr .rcx _ rfl) trivial ⟨b, h1, h2, h3⟩
  · exact .done _ ⟨hk, .inr hs⟩
  · obtain ⟨b, h1, h2, h3, h4⟩ := key s1 hk _ (hr .r9 _ rfl) (hr .r8 _ rfl)
    exact short s1 hk hs (hr .rax _ rfl) trivial
      ⟨b, h1, Nat.pos_of_ne_zero fun h ↦ ne64 hc.1 (BitVec.eq_of_toNat_eq (h4.trans h)), h2, h3⟩

end

end

end ProverAsm.Runtime.Topo.PerfCores
