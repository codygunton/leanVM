module

public import ProverAsm.Runtime.X64.Topology.PathBack.AsPath
public import ProverAsm.Heavy
-- The registers' indices, and the walks' states, which this file unfolds.
import all Kraken.X64.Semantics
import all ProverAsm.Runtime.X64.Topology.PathBack.AsPathWalks

/-!
# `Components::as_path` meets its contract

The entry copies `self`; a front past the root (`F = 2`) drops separators and `.` components from the path's start
(`at40`, whose rounds each drop a byte or more); then the back, when it is in the body, starts one of the three loops of
`AsPath.lean`. None of the function's slice checks fails, so it returns: `asPath_mem`. `asPath_spec` is the form for
the other directories.
-/

namespace ProverAsm.Runtime.Topo.PathBack.AsPath

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Runtime.PathAsPath (code jumpTargets)

@[expose] public section

/-- **The state before the back's loops**: the copy, and the front's state and the root byte in RCX and RAX. -/
structure Hd (S : Nat) (p : BitVec 64) (n F R : Nat) (m0 : MachineData) (q : BitVec 64) (len : Nat) (m : MachineData) :
    Prop extends St S p n m0 q len m where
  loc : Loc m0 q len F R m
  rcx : (reg m .rcx).toNat = F
  rax : (reg m .rax).toNat = R

/-- **The state while the path's start is dropped**: the copy's pointer and length are old. -/
structure Tr (S : Nat) (p : BitVec 64) (n R : Nat) (m0 : MachineData) (q : BitVec 64) (len : Nat) (m : MachineData) :
    Prop extends St S p n m0 q len m where
  old : ∃ q' len', Loc m0 q' len' 2 R m
  rcx : (reg m .rcx).toNat = 2
  rax : (reg m .rax).toNat = R

/-- `cmp $2, %cl; setb`. -/
def frontBit : Sym := .ite (.cmp .ult .W8 (.reg .rcx) (.lit 2)) (.lit 1) (.lit 0)

end

public section

section
variable [Host] {S S0 k : Nat} {p q : BitVec 64} {n len F R : Nat} {m0 m1 : MachineData}

/-- The registers of `Tr` that a leaf keeps. -/
theorem Tr.leaf (h : Tr S p n R m0 q len m1) {E : Env} {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m1 (regsOf 192 m0 [] Rs)) {L : SState} {m2 : MachineData} (hm : Match E L m2) {q' : BitVec 64}
    {len' : Nat} (hs : St S p n m0 q' len' m2) (q1 : L.reg .rcx = some (.reg .rcx)) (q2 : L.reg .rax = some (.reg .rax))
    (hw : ((List.range 59).all fun i ↦ findWrite 0 (80 + i) L.mem == none) = true) : Tr S p n R m0 q' len' m2 where
  toSt := hs
  old := by
    obtain ⟨a, b, h1⟩ := h.old
    exact ⟨a, b, h1.leaf hE hm hw⟩
  rcx := hE.keepN hm q1 h.rcx
  rax := hE.keepN hm q2 h.rax

theorem Hd.leaf (h : Hd S p n F R m0 q len m1) {E : Env} {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E m1 (regsOf 192 m0 [] Rs)) {L : SState} {m2 : MachineData} (hm : Match E L m2)
    (hs : St S p n m0 q len m2) (q5 : L.reg .r15 = some (.ptr 0 8)) (q6 : L.reg .r12 = some (.ptr 0 80))
    (hw : ((List.range 59).all fun i ↦ findWrite 0 (80 + i) L.mem == none) = true) : Lp S p n F R m0 q len m2 where
  toSt := hs
  loc := h.loc.leaf hE hm hw
  r15 := (hm.regs .r15 _ q5).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
  r12 := (hm.regs .r12 _ q6).trans (hE.ptr (r := 0) (o := 80) rfl rfl)

/-- **No root**: the loop at `147`, or the end on an empty path. -/
theorem at140 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hF : F < 2) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 140)) (h : Hd S p n F 0 m0 q len st.data) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  refine h.i.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w140 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 _ ↦ ?_
  have vb : ((Sym.reg .rbx).eval E).toNat = len := hE.regN h.rbx
  have e0 := eq_val (env := E) (w := .W64) (b := .lit 0) (w64 (and_self_toNat vb)) (w64 (lit_toNat (by decide)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have h2 := of_decide_eq_true (e0.symm.trans hc.1)
    have h3 := h.toSt.leaf hE hm h1 rfl rfl rfl rfl
    rw [h2] at h3
    refine at172_empty hp hs hS' st1 hpc1 h3 ?_
    rw [show reg st1.data .rax = _ from hm.regs .rax _ rfl, vb, h2]
  · have h2 := of_decide_eq_false (e0.symm.trans hc.1)
    exact at147 hp hC hs hS hP hF len st1 (Nat.pos_of_ne_zero h2) hpc1
      (h.leaf hE hm (h.toSt.leaf hE hm h1 rfl rfl rfl rfl) rfl rfl (by decide))

/-- **The front past the root**: the loop at `109`. -/
theorem at103 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hR : R ≤ 1) (hF : ¬ F < 2) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 103))
    (h : Hd S p n F R m0 q len st.data) (h13 : (reg st.data .r13).toNat = 0) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  refine h.i.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w103 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 _ ↦ ?_
  have e0 := be_val (env := E) (w := .W64) (a := .reg .rbx) (b := .reg .r13) (w64 (hE.regN h.rbx))
    (w64 (hE.regN h13))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact at128 hp hs hS' hpc1 (h.toSt.leaf hE hm h1 rfl rfl rfl rfl)
  · have h2 := of_decide_eq_false (e0.symm.trans hc.1)
    refine at109 hp hC hs hS hP hR (fun len ↦ ?_) len st1 (by omega) hpc1
      (h.leaf hE hm (h.toSt.leaf hE hm h1 rfl rfl rfl rfl) rfl rfl (by decide)) (hE.keepN hm rfl h13)
    unfold lbe
    rw [ite_eq_right hF]

/-- **The back in the body**: which loop. -/
theorem at79 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hR : R ≤ 1) (hF : F < 256) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 79))
    (h : Hd S p n F R m0 q len st.data) (h13 : (reg st.data .r13).toNat = (if F < 2 then 1 else 0) * R) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  refine h.i.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w79 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 _ ↦ ?_
  have vc : ((Sym.reg .rcx).eval E).toNat = F := hE.regN h.rcx
  have va : ((Sym.reg .rax).eval E).toNat = R := hE.regN h.rax
  have e0 := above_val (env := E) (w := .W8) (b := .lit 1) (w8 vc hF) (w8 (lit_toNat (by decide)) (by decide))
  have e1 := eq_val (env := E) (w := .W8) (b := .lit 0) (and_self8 va hR) (w8 (lit_toNat (by decide)) (by decide))
  have e2 := be_val (env := E) (w := .W64) (a := .reg .rbx) (b := .reg .r13) (w64 (hE.regN h.rbx))
    (w64 (hE.regN h13))
  have hd : ∀ {L : SState}, Match E L st1.data → St S p n m0 q len st1.data → L.reg .rcx = some (.reg .rcx) →
      L.reg .rax = some (.reg .rax) →
      ((List.range 59).all fun i ↦ findWrite 0 (80 + i) L.mem == none) = true → Hd S p n F R m0 q len st1.data :=
    fun hm h2 q1 q2 q4 ↦
      { toSt := h2
        loc := h.loc.leaf hE hm q4
        rcx := hE.keepN hm q1 h.rcx
        rax := hE.keepN hm q2 h.rax }
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · have h2 := of_decide_eq_true (e0.symm.trans hc.1)
    have h3 : ¬ F < 2 := by omega
    refine at103 hp hC hs hS hP hR h3 hpc1 (hd hm (h.toSt.leaf hE hm h1 rfl rfl rfl rfl) rfl rfl (by decide)) ?_
    exact hE.keepN hm rfl (h13.trans (by rw [ite_eq_right h3, Nat.zero_mul]))
  · have h2 := of_decide_eq_false (e0.symm.trans hc.2.1)
    have h3 := of_decide_eq_true (e1.symm.trans hc.1)
    subst h3
    exact at140 hp hC hs hS hP (by omega) hpc1
      (hd hm (h.toSt.leaf hE hm h1 rfl rfl rfl rfl) rfl rfl (by decide))
  · exact at128 hp hs hS' hpc1 (h.toSt.leaf hE hm h1 rfl rfl rfl rfl)
  · have h2 := of_decide_eq_false (e0.symm.trans hc.2.2.1)
    have h3 := of_decide_eq_false (e1.symm.trans hc.2.1)
    have h4 := of_decide_eq_false (e2.symm.trans hc.1)
    have h5 : F < 2 := by omega
    have h6 : R = 1 := by omega
    subst h6
    rw [ite_eq_left h5, Nat.mul_one] at h13 h4
    refine at88 hp hC hs hS hP hR (fun len ↦ ?_) len st1 (by omega) hpc1
      (h.leaf hE hm (h.toSt.leaf hE hm h1 rfl rfl rfl rfl) rfl rfl (by decide)) (hE.keepN hm rfl h13)
    unfold lbe
    rw [ite_eq_left h5, ite_eq_right Nat.one_ne_zero]

/-- **Before the back's loops**: it is in the body, or the function returns. -/
theorem at72 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hR : R ≤ 1) (hF : F < 256) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 72))
    (h : Hd S p n F R m0 q len st.data) : Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  refine h.i.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w72 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 _ ↦ ?_
  have vc : ((Sym.reg .rcx).eval E).toNat = F := hE.regN h.rcx
  have va : ((Sym.reg .rax).eval E).toNat = R := hE.regN h.rax
  have hbit : frontBit.eval E = BitVec.ofNat 64 (if F < 2 then 1 else 0) := by
    show (if (SBool.cmp .ult .W8 (.reg .rcx) (.lit 2)).eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [ult_val (y := 2) (w8 vc hF) (w8 (lit_toNat (by decide)) (by decide))]
    by_cases h3 : F < 2
    · rw [ite_eq_left (decide_eq_true h3), ite_eq_left h3]
    · rw [ite_eq_right (by rw [decide_eq_false h3]; decide), ite_eq_right h3]
  have hroot : (UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 ((Sym.reg .rdx).eval E)
      (frontBit.eval E)) (BinOp.apply .and .W8 (BinOp.apply .merge .W8 ((Sym.reg .rdx).eval E) (frontBit.eval E))
        ((Sym.reg .rax).eval E)))).toNat = (if F < 2 then 1 else 0) * R := by
    rw [hbit, eq_ofNat va]
    exact rootBit _ (by split <;> decide) hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact at128 hp hs hS' hpc1 (h.toSt.leaf hE hm h1 rfl rfl rfl rfl)
  · refine at79 hp hC hs hS hP hR hF hpc1
      { toSt := h.toSt.leaf hE hm h1 rfl rfl rfl rfl
        loc := h.loc.leaf hE hm (by decide)
        rcx := hE.keepN hm rfl h.rcx
        rax := hE.keepN hm rfl h.rax } ?_
    rw [show reg st1.data .r13 = _ from hm.regs .r13 _ rfl]
    exact hroot

/-- The new start and length go into the copy. -/
theorem at69 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hR : R ≤ 1) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 69)) (h : Tr S p n R m0 q len st.data) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  refine h.i.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w69 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 _ ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨q', len', h2⟩ := h.old
  have h3 := word_written hm (r := 0) (o := 80) (n := 8) (b := fr 192 m0) (sz := 200) (hE.at_ rfl) (by decide)
    (v := .reg .r14) (by decide) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have h4 := word_written hm (r := 0) (o := 88) (n := 8) (b := fr 192 m0) (sz := 200) (hE.at_ rfl) (by decide)
    (v := .reg .rbx) (by decide) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rw [show (Sym.reg .r14).eval E = q from (hE.regv _).trans h.r14] at h3
  rw [show ((Sym.reg .rbx).eval E).toNat = len by rw [hE.regv]; exact h.rbx] at h4
  exact at72 hp hC hs hS hP hR (by decide) hpc1
    { toSt := h.toSt.leaf hE hm h1 rfl rfl rfl rfl
      loc := ⟨h3, h4, hE.wordKeep hm (r := 0) rfl (by decide) (by decide) h2.front,
        hE.wordKeep hm (r := 0) rfl (by decide) (by decide) h2.root, h2.front0, h2.root0⟩
      rcx := hE.keepN hm rfl h.rcx
      rax := hE.keepN hm rfl h.rax }

/-- **A dropped component**: `a` bytes and `d` of its separator, one byte or more; `IH` the loop on what is left. -/
theorem at61 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hR : R ≤ 1) {a d : Nat} (h1 : 0 < a + d) (h2 : a + d ≤ len)
    (IH : ∀ (q' : BitVec 64) (len' : Nat) (st : MachineState), len' < len → 0 < len' →
      st.pc = Host.addrOf (k + 40) → Tr S p n R m0 q' len' st.data → (reg st.data .rsi).toNat = 0 →
      Eventually (step1 Host.exe) (Goal S p n m0) st)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 61)) (h : Tr S p n R m0 q len st.data)
    (hsi : (reg st.data .rsi).toNat = a) (hdi : (reg st.data .rdi).toNat = d) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  have hlen : len < 2 ^ 64 := by rw [← h.rbx]; exact BitVec.isLt _
  refine h.i.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w61 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h3 _ ↦ ?_
  have vb : ((Sym.reg .rbx).eval E).toNat = len := hE.regN h.rbx
  have vs : ((Sym.bin .add .W64 (.reg .rsi) (.reg .rdi)).eval E).toNat = a + d :=
    add_val (hE.regN hsi) (hE.regN hdi) (Nat.lt_of_le_of_lt h2 hlen)
  have vd := sub_val vb vs h2
  have e0 := ult_val (env := E) (w := .W64) (w64 vb) (w64 vs)
  have e1 := ne_val (env := E) (w := .W64) (w64 vb) (w64 vs)
  -- The new start.
  have hq : ∀ {L : SState}, Match E L st1.data →
      L.reg .r14 = some (.bin .add .W64 (.bin .add .W64 (.reg .rsi) (.reg .rdi)) (.reg .r14)) →
      reg st1.data .r14 = q + BitVec.ofNat 64 (a + d) := fun hm h4 ↦ by
    refine (hm.regs .r14 _ h4).trans ?_
    rw [add64, eq_ofNat vs, hE.regv, show st.data.regs.get64 .r14 = q from h.r14]
    exact BitVec.add_comm _ _
  have hs1 : ∀ {L : SState}, Match E L st1.data → L.reg .rsp = some (.ptr 0 8) → L.reg .rbp = some (.ptr 0 184) →
      L.reg .r14 = some (.bin .add .W64 (.bin .add .W64 (.reg .rsi) (.reg .rdi)) (.reg .r14)) →
      (reg st1.data .rbx).toNat = len - (a + d) →
      St S p n m0 (q + BitVec.ofNat 64 (a + d)) (len - (a + d)) st1.data := fun hm q1 q2 q3 q4 ↦
    { i := h3
      rsp := (hm.regs .rsp _ q1).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
      rbp := (hm.regs .rbp _ q2).trans (hE.ptr (r := 0) (o := 184) rfl rfl)
      r14 := hq hm q3
      rbx := q4
      part := h.part.skip (let ⟨_, _, h⟩ := h.old; h.front0) h1 h2 }
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · have h4 := of_decide_eq_true (e0.symm.trans hc.1)
    omega
  · have h4 := of_decide_eq_true (e1.symm.trans hc.1)
    refine IH _ _ st1 (by omega) (by omega) hpc1 (h.leaf hE hm (hs1 hm rfl rfl rfl ?_) rfl rfl (by decide)) ?_
    · rw [show reg st1.data .rbx = _ from hm.regs .rbx _ rfl]
      exact vd
    · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rfl]
      exact lit_toNat (by decide)
  · have h4 := Classical.not_not.mp (of_decide_eq_false (e1.symm.trans hc.1))
    refine at69 hp hC hs hS hP hR hpc1 (h.leaf hE hm (hs1 hm rfl rfl rfl ?_) rfl rfl (by decide))
    rw [show reg st1.data .rbx = _ from hm.regs .rbx _ rfl, lit_toNat (by decide)]
    omega

/-- **The end of the first component**, `a` bytes with `d` of its separator: it is dropped when it is `.`. -/
theorem at56 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hR : R ≤ 1) {a d : Nat} (h1 : 0 < a + d) (h2 : a + d ≤ len)
    (IH : ∀ (q' : BitVec 64) (len' : Nat) (st : MachineState), len' < len → 0 < len' →
      st.pc = Host.addrOf (k + 40) → Tr S p n R m0 q' len' st.data → (reg st.data .rsi).toNat = 0 →
      Eventually (step1 Host.exe) (Goal S p n m0) st)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 56)) (h : Tr S p n R m0 q len st.data)
    (hsi : (reg st.data .rsi).toNat = a) (hdi : (reg st.data .rdi).toNat = d) :
    Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  have F' := fn hs hS'
  have hq := h.part.off hP
  have hq0 : q + BitVec.ofNat 64 0 = q := BitVec.add_zero _
  refine h.i.walk hp F' [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w56 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h3 _ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact at69 hp hC hs hS hP hR hpc1 (h.leaf hE hm (h.toSt.leaf hE hm h3 rfl rfl rfl rfl) rfl rfl (by decide))
  · have ht := h.leaf hE hm (h.toSt.leaf hE hm h3 rfl rfl rfl rfl) rfl rfl (by decide)
    have hsi1 : (reg st1.data .rsi).toNat = a := hE.keepN hm rfl hsi
    have hdi1 : (reg st1.data .rdi).toNat = d := hE.keepN hm rfl hdi
    clear hm hc hE
    refine ht.i.walk hp F' [] [(q, 1)] (fun r hr ↦ ?_) .nil (fun _ hr ↦ nomatch hr) w59 0 [] (by decide)
      ⟨rfl, rfl, trivial⟩ rfl hpc1 (fun E hE ↦ ?_) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
      (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st2 hE ⟨hm, hc, hpc2⟩ h4 _ ↦ ?_
    · simp only [List.nil_append, List.mem_singleton] at hr
      subst hr
      have := hq.part (o := 0) (k := 1) (by omega) (by decide)
      rw [hq0] at this
      exact ⟨this, Nat.one_pos⟩
    · obtain ⟨g1, g2, -⟩ := ht.toSt.regs hE
      exact ⟨g1, g2, ht.r14.trans (hE.ptr0 (r := 1) rfl).symm, trivial⟩
    have hs2 : ∀ {L : SState}, Match E L st2.data → L.reg .rsp = some (.ptr 0 8) → L.reg .rbp = some (.ptr 0 184) →
        L.reg .r14 = some (.ptr 1 0) → L.reg .rbx = some (.reg .rbx) → St S p n m0 q len st2.data :=
      fun hm q1 q2 q3 q4 ↦
        { i := h4
          rsp := (hm.regs .rsp _ q1).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
          rbp := (hm.regs .rbp _ q2).trans (hE.ptr (r := 0) (o := 184) rfl rfl)
          r14 := hE.ptrR hm (r := 1) rfl q3
          rbx := hE.keepN hm q4 ht.rbx
          part := ht.part }
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact at69 hp hC hs hS hP hR hpc2 (ht.leaf hE hm (hs2 hm rfl rfl rfl rfl) rfl rfl (by decide))
    · exact at61 hp hC hs hS hP hR h1 h2 IH hpc2 (ht.leaf hE hm (hs2 hm rfl rfl rfl rfl) rfl rfl (by decide))
        (hE.keepN hm rfl hsi1) (hE.keepN hm rfl hdi1)

/-- **The search of the first separator** from byte `j`, `d` bytes before the end; `IH` the loop on a shorter path. -/
theorem scan (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hR : R ≤ 1)
    (IH : ∀ (q' : BitVec 64) (len' : Nat) (st : MachineState), len' < len → 0 < len' →
      st.pc = Host.addrOf (k + 40) → Tr S p n R m0 q' len' st.data → (reg st.data .rsi).toNat = 0 →
      Eventually (step1 Host.exe) (Goal S p n m0) st) (d : Nat) :
    ∀ (j : Nat) (st : MachineState), j + 1 + d = len → st.pc = Host.addrOf (k + 40) →
      Tr S p n R m0 q len st.data → (reg st.data .rsi).toNat = j →
      Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  have F' := fn hs hS'
  induction d with
  | zero | succ d ih =>
    intro j st hj hpc h hsi
    have hq := h.part.off hP
    have hlen : len < 2 ^ 64 := by rw [← h.rbx]; exact BitVec.isLt _
    refine h.i.walk hp F' [] [(q + BitVec.ofNat 64 j, 1)] (fun r hr ↦ ?_) .nil (fun _ hr ↦ nomatch hr) w40 0 []
      (by decide) ⟨rfl, rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun E hE ↦ ⟨?_, trivial⟩)
      (fun _ _ _ hw ↦ nomatch hw) (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h3 _ ↦ ?_
    · simp only [List.nil_append, List.mem_singleton] at hr
      subst hr
      exact ⟨hq.part (by omega) Nat.one_pos, Nat.one_pos⟩
    · show ((Sym.reg .r14).eval E + (Sym.reg .rsi).eval E) = E.base 1 + BitVec.ofInt 64 0
      rw [hE.base (r := 1) rfl, hE.regv, hE.regv, show st.data.regs.get64 .r14 = q from h.r14,
        show st.data.regs.get64 .rsi = _ from eq_ofNat hsi]
      exact (BitVec.add_zero _).symm
    have vb : ((Sym.reg .rbx).eval E).toNat = len := hE.regN h.rbx
    have vs : ((Sym.reg .rsi).eval E).toNat = j := hE.regN hsi
    have vj : ((Sym.bin .add .W64 (.reg .rsi) (.lit 1)).eval E).toNat = j + 1 :=
      add_val vs (lit_toNat (by decide)) (by omega)
    have e0 := eq_val (env := E) (w := .W64) (b := .lit 0) (w64 (and_self_toNat vs)) (w64 (lit_toNat (by decide)))
    have e1 := ne_val (env := E) (w := .W64) (w64 vb) (w64 vj)
    have e2 := ne_val (env := E) (w := .W64) (b := .lit 0) (w64 (and_self_toNat vb)) (w64 (lit_toNat (by decide)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl | rfl
    · -- A separator first.
      have h4 := of_decide_eq_true (e0.symm.trans hc.1)
      subst h4
      refine at61 hp hC hs hS hP hR (a := 0) (d := 1) (by decide) (by omega) IH hpc1
        (h.leaf hE hm (h.toSt.leaf hE hm h3 rfl rfl rfl rfl) rfl rfl (by decide))
        (hE.keepN hm rfl hsi) ?_
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rfl]
      exact lit_toNat (by decide)
    · refine at56 hp hC hs hS hP hR (a := j) (d := 1) (Nat.succ_pos _) (by omega) IH hpc1
        (h.leaf hE hm (h.toSt.leaf hE hm h3 rfl rfl rfl rfl) rfl rfl (by decide))
        (hE.keepN hm rfl hsi) ?_
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rfl]
      exact lit_toNat (by decide)
    · have h4 := of_decide_eq_true (e1.symm.trans hc.1)
      first
        | exact absurd hj (by omega)
        | refine ih (j + 1) st1 (by omega) hpc1
            (h.leaf hE hm (h.toSt.leaf hE hm h3 rfl rfl rfl rfl) rfl rfl (by decide)) ?_
          rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rfl]
          exact vj
    · -- No separator: the whole path.
      refine at56 hp hC hs hS hP hR (a := len) (d := 0) (by omega) (Nat.le_refl _) IH hpc1
        (h.leaf hE hm (h.toSt.leaf hE hm h3 rfl rfl rfl rfl) rfl rfl (by decide)) ?_ ?_
      · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rfl]
        exact vb
      · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rfl]
        exact lit_toNat (by decide)
    · have h4 := Classical.not_not.mp (of_decide_eq_false (e2.symm.trans hc.1))
      omega

/-- **The loop over the path's start.** -/
theorem at40 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hR : R ≤ 1) (len : Nat) : ∀ (q : BitVec 64) (st : MachineState), 0 < len → st.pc = Host.addrOf (k + 40) →
      Tr S p n R m0 q len st.data → (reg st.data .rsi).toNat = 0 →
      Eventually (step1 Host.exe) (Goal S p n m0) st := by
  induction len using Nat.strongRecOn with
  | ind len ih =>
  intro q st h0 hpc h hsi
  exact scan hp hC hs hS hP hR (fun q' len' st h1 h2 h3 h4 h5 ↦ ih len' h1 q' st h2 h3 h4 h5) (len - 1) 0 st
    (by omega) hpc h hsi

/-- **After the entry's copy.** -/
theorem at32 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hs : StackOk m0 S) (hS : 192 + S0 ≤ S) (hP : Off S m0 p n)
    (hR : R ≤ 1) (hF : F < 256) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 32))
    (h : Hd S p n F R m0 q len st.data) : Eventually (step1 Host.exe) (Goal S p n m0) st := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  refine h.i.walk hp (fn hs hS') [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w32 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 _ ↦ ?_
  have vb : ((Sym.reg .rbx).eval E).toNat = len := hE.regN h.rbx
  have e0 := ne_val (env := E) (w := .W8) (a := .reg .rcx) (b := .lit 2) (w8 (hE.regN h.rcx) hF)
    (w8 (lit_toNat (by decide)) (by decide))
  have e1 := eq_val (env := E) (w := .W64) (b := .lit 0) (w64 (and_self_toNat vb)) (w64 (lit_toNat (by decide)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · exact at72 hp hC hs hS hP hR hF hpc1
      { toSt := h.toSt.leaf hE hm h1 rfl rfl rfl rfl
        loc := h.loc.leaf hE hm (by decide)
        rcx := hE.keepN hm rfl h.rcx
        rax := hE.keepN hm rfl h.rax }
  · have h2 := of_decide_eq_true (e1.symm.trans hc.1)
    subst h2
    refine at128 hp hs hS' hpc1
      { i := h1
        rsp := (hm.regs .rsp _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
        rbp := (hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 184) rfl rfl)
        r14 := (hE.keepR hm rfl).trans h.r14
        rbx := ?_
        part := h.part }
    rw [show reg st1.data .rbx = _ from hm.regs .rbx _ rfl]
    exact lit_toNat (by decide)
  · have h2 := of_decide_eq_false (e1.symm.trans hc.1)
    obtain rfl := Classical.not_not.mp (of_decide_eq_false (e0.symm.trans hc.2.1))
    refine at40 hp hC hs hS hP hR len q st1 (Nat.pos_of_ne_zero h2) hpc1
      { toSt := h.toSt.leaf hE hm h1 rfl rfl rfl rfl
        old := ⟨q, len, h.loc.leaf hE hm (by decide)⟩
        rcx := hE.keepN hm rfl h.rcx
        rax := hE.keepN hm rfl h.rax } ?_
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rfl]
    exact lit_toNat (by decide)

/-- **The run from the entry.** -/
theorem run_ok (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hP : AsPathPre S p n F R m0) (hS : 192 + S0 ≤ S) :
    Eventually (step1 Host.exe) (Goal S p n m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 192 ≤ S := Nat.le_trans (Nat.le_add_right 192 S0) hS
  have hF : F < 256 := by
    rw [← hP.comps.front.2]
    exact wordOf_lt_pow _ _ 1
  have hR := hP.root
  have hR' : R < 256 := Nat.lt_of_le_of_lt hR (by decide)
  have hn : n < 2 ^ 64 := by
    rw [← hP.comps.len.2]
    exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  refine (In.start (kp := kp) (fn0 hP.stk hS') hP.df).walk hp (fn0 hP.stk hS') (st := ⟨m0, Host.addrOf (k + 0)⟩) []
    [(reg m0 .rdi, 59)] (fun r hr ↦ ?_) .nil (fun _ hw ↦ nomatch hw) wEntry 0 [] (by decide)
    ⟨rfl, rfl, trivial⟩ rfl rfl (fun E hE ↦ ⟨?_, (hE.ptr0 (r := 1) rfl).symm, trivial⟩)
    (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw) (fun _ _ _ hq ↦ absurd hq inLim_nil)
    fun lf hlf E st1 hE ⟨hm, hc3, hpc1⟩ h2 hs ↦ ?_
  · simp only [List.nil_append, List.mem_singleton] at hr
    subst hr
    exact ⟨hP.self, Nat.succ_pos _⟩
  · exact fr_top.symm.trans (hE.ptr (r := 0) (o := 192) rfl rfl).symm
  have h0 : reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi := BitVec.add_zero _
  have vp : (Sym.load 1 0 8).eval E = p := by
    rw [hE.load (r := 1) rfl (by rw [h0]; exact hP.comps.ptr), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have vn : ((Sym.load 1 8 8).eval E).toNat = n := hE.loadN (r := 1) rfl hP.comps.len hn
  have vF : ((Sym.load 1 56 1).eval E).toNat = F := hE.loadN (r := 1) rfl hP.comps.front (Nat.lt_trans hF (by decide))
  have vR : ((Sym.load 1 58 1).eval E).toNat = R := hE.loadN (r := 1) rfl hP.comps.root (Nat.lt_trans hR' (by decide))
  -- Both leaves: the copy, whatever the front component.
  have fin : ∀ {L : SState}, Match E L st1.data → savesOk L rs = true → L.reg .rsp = some (.ptr 0 8) →
      L.reg .rbp = some (.ptr 0 184) → L.reg .r14 = some (.load 1 0 8) → L.reg .rbx = some (.load 1 8 8) →
      L.reg .rcx = some (.un (.zext .W8) .W32 (.load 1 56 1)) →
      L.reg .rax = some (.un (.zext .W8) .W32 (.load 1 58 1)) →
      (∀ i < 8, findWrite 0 (80 + i) L.mem = some (.load 1 0 8, i)) →
      (∀ i < 8, findWrite 0 (88 + i) L.mem = some (.load 1 8 8, i)) →
      (∀ i < 1, findWrite 0 (136 + i) L.mem = some (.un .trunc .W8 (.un (.zext .W8) .W32 (.load 1 56 1)), i)) →
      (∀ i < 1, findWrite 0 (138 + i) L.mem = some (.un .trunc .W8 (.un (.zext .W8) .W32 (.load 1 58 1)), i)) →
      Hd S p n F R m0 p n st1.data := fun hm q0 q1 q2 q3 q4 q5 q6 w1 w2 w3 w4 ↦ by
    have f1 := word_written hm (r := 0) (o := 80) (n := 8) (b := fr 192 m0) (sz := 200) (hE.at_ rfl) (by decide) w1
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    have f2 := word_written hm (r := 0) (o := 88) (n := 8) (b := fr 192 m0) (sz := 200) (hE.at_ rfl) (by decide) w2
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    have f3 := word_written hm (r := 0) (o := 136) (n := 1) (b := fr 192 m0) (sz := 200) (hE.at_ rfl) (by decide) w3
      (by rw [trunc_zext_val vF hF]; exact hF)
    have f4 := word_written hm (r := 0) (o := 138) (n := 1) (b := fr 192 m0) (sz := 200) (hE.at_ rfl) (by decide) w4
      (by rw [trunc_zext_val vR hR']; exact hR')
    rw [vp] at f1
    rw [vn] at f2
    rw [trunc_zext_val vF hF] at f3
    rw [trunc_zext_val vR hR'] at f4
    exact
      { i := h2.save (saves_written hE hm q0 (by decide))
        rsp := (hm.regs .rsp _ q1).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
        rbp := (hm.regs .rbp _ q2).trans (hE.ptr (r := 0) (o := 184) rfl rfl)
        r14 := (hm.regs .r14 _ q3).trans vp
        rbx := by rw [show reg st1.data .rbx = _ from hm.regs .rbx _ q4]; exact vn
        part := ⟨0, (BitVec.add_zero _).symm, by omega, .inl rfl, fun _ _ h ↦ absurd h (Nat.lt_irrefl n)⟩
        loc := ⟨f1, f2, f3, f4, hP.comps.front, hP.comps.root⟩
        rcx := by rw [show reg st1.data .rcx = _ from hm.regs .rcx _ q5]; exact zext_val vF hF
        rax := by rw [show reg st1.data .rax = _ from hm.regs .rax _ q6]; exact zext_val vR hR' }
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact at32 hp hC hP.stk hS hP.path hR hF hpc1 (fin hm (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (by decide) (by decide))
  · exact at32 hp hC hP.stk hS hP.path hR hF hpc1 (fin hm (by decide) rfl rfl rfl rfl rfl rfl (by decide) (by decide)
      (by decide) (by decide))

end

/-- **`Components::as_path` meets its contract.** -/
theorem asPath_mem [Host] {k S S0 : Nat} (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hS : 192 + S0 ≤ S) :
    AsPathMem S := by
  intro p n F R m0 hP
  rw [show Kraken.label! asPathLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine (run_ok hp hC hP hS).mono fun st ⟨h1, h2, h3, i, j, h4, h5, h6, h7, h8, h9⟩ ↦
    ⟨h1, h2, h3, i, j, h4, h5, h6, h7, fun hF ↦ ?_⟩
  subst hF
  have h0 : i = 0 := h8.resolve_right fun h ↦ absurd (hP.comps.front.2.symm.trans h.2) (by decide)
  exact ⟨h0, fun hs hj ↦ h9 h0 (fun h ↦ hs (hP.comps.root.2.symm.trans h.2)) hj⟩

/-- **The same with the runtime's state**, which it leaves as it is. -/
theorem asPath_spec [Host] {rt : Runtime} {S : Nat} (h : AsPathMem S) : AsPathSpec rt S := by
  intro σ p n m ⟨h0, h1, h2, h3, h4, R, hR, h5⟩
  have hF : ∃ F, WordAt m.dmem (reg m .rdi + 56#64) 1 F :=
    ⟨_, wordAt_byte (a := reg m .rdi + 56#64) (h1.1 56 (by decide))⟩
  obtain ⟨F, hF⟩ := hF
  refine Eventually.mono (h p n F R m ⟨h0.1.1.1, h0.1.2.1, ⟨h1.1, h1.2.1, fun i hi ↦ (h1.2.2 i hi).2⟩,
    ⟨h4.1, h4.2.1, fun i hi ↦ (h4.2.2 i hi).2⟩, ⟨h2, h3, hF, h5⟩, hR⟩) fun st ⟨h6, h7, h8, i, j, h9, h10, h11, h12, _⟩ ↦
    .inl ⟨h6, h7, h8.eff h0 (fun _ h ↦ h.elim) (fun _ _ _ _ h ↦ h), i, j, h9, h10, h11, h12⟩

end

end ProverAsm.Runtime.Topo.PathBack.AsPath
