module

public import ProverAsm.Runtime.X64.Topology.PathBack.Contract
public import ProverAsm.Runtime.X64.Topology.PathBack.Val
public import ProverAsm.Runtime.X64.Topology.PathBack.ParseWalks
-- The registers' indices, and the walks' states, which this file unfolds.
import all Kraken.X64.Semantics
import all ProverAsm.Runtime.X64.Topology.PathBack.ParseWalks

/-!
# `Components::parse_next_component_back` meets its contract

`Scan` is the search for the last `/`, from the byte `e` down; `Found` the component's start `c`; `Tail` the tag's
last tests. `at27`, `at43`, `at51`, `at68`, `at9` and `dot` run from the cuts to the return,
`parse_spec` from the entry.
-/

namespace ProverAsm.Runtime.Topo.PathBack.Parse

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Runtime.PathParseBack (code jumpTargets)

@[expose] public section

/-- The bytes the function writes for its caller. -/
abbrev G (m0 : MachineData) : BitVec 64 → Prop := InRange (reg m0 .rdi) 32

/-- What the function's run reaches. -/
def Goal (S : Nat) (p : BitVec 64) (n F R : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ MemEff S (G m0) m0 st.data ∧
    ∃ c z t, LastComp n (lbe F R n (bts m0.dmem p)) (bts m0.dmem p) c z t ∧ WordAt st.data.dmem (reg m0 .rdi) 8 z ∧
      WordAt st.data.dmem (reg m0 .rdi + 8#64) 1 t

/-- The registers of every state after the entry. -/
structure Regs (S : Nat) (m0 m : MachineData) : Prop where
  i : In S 8 (G m0) rs kp m0 m
  rsp : reg m .rsp = fr 8 m0
  rdi : reg m .rdi = reg m0 .rdi

/-- **The search** from the byte `e` down to the first that counts, `l`. -/
structure Scan (S : Nat) (p : BitVec 64) (n l : Nat) (m0 : MachineData) (e : Nat) (m : MachineData) : Prop
    extends Regs S m0 m where
  r8 : reg m .r8 = p
  rdx : (reg m .rdx).toNat = n
  rax : (reg m .rax).toNat = l
  rcx : reg m .rcx = p + BitVec.ofNat 64 l
  rsi : (reg m .rsi).toNat = 0
  r9 : reg m .r9 = -reg m .rax
  r11 : (reg m .r11).toNat = e
  le : l ≤ e
  en : e ≤ n
  nos : ∀ i, e ≤ i → i < n → bts m0.dmem p i ≠ 47

/-- **The component** from the byte `c`, after a separator (`s = 1`) or none. -/
structure Found (S : Nat) (p : BitVec 64) (n l : Nat) (m0 : MachineData) (c s : Nat) (m : MachineData) : Prop
    extends Regs S m0 m where
  r8 : reg m .r8 = p
  rax : (reg m .rax).toNat = c
  rcx : reg m .rcx = p + BitVec.ofNat 64 c
  rsi : (reg m .rsi).toNat = s
  le : l ≤ c
  cn : c ≤ n
  sep : (c = l ∧ s = 0) ∨ (l < c ∧ bts m0.dmem p (c - 1) = 47 ∧ s = 1)
  nos : ∀ i, c ≤ i → i < n → bts m0.dmem p i ≠ 47

/-- **The last tests** of a component of one or two bytes. -/
structure Tail (S : Nat) (p : BitVec 64) (n l : Nat) (m0 : MachineData) (c s : Nat) (m : MachineData) : Prop
    extends Found S p n l m0 c s m where
  rdx : (reg m .rdx).toNat = n - c
  r9 : low .W8 (reg m .r9) = 255#8

end

public section

theorem tagOf_none {k x y : Nat} (h : k = 0 ∨ (k = 1 ∧ x = 46)) : tagOf k x y = 255 := by
  unfold tagOf
  split <;> omega

theorem tagOf_dots {k x y : Nat} (h : k = 2 ∧ x = 46 ∧ y = 46) : tagOf k x y = 8 := by
  unfold tagOf
  rw [ite_eq_right (by omega), ite_eq_left h]

theorem tagOf_name {k x y : Nat} (h0 : ¬ (k = 0 ∨ (k = 1 ∧ x = 46))) (h : ¬ (k = 2 ∧ x = 46 ∧ y = 46)) :
    tagOf k x y = 9 := by
  unfold tagOf
  rw [ite_eq_right h0, ite_eq_right h]

section
variable {S : Nat} {p : BitVec 64} {n F R : Nat} {m0 m : MachineData}

theorem fn0 (hP : ParsePre S p n F R m0) (hS : 8 ≤ S) : Fn S 8 8 (G m0) [] m0 :=
  ⟨hP.stk, hS, Nat.le_refl _, fun _ h ↦ (nomatch h), fun _ hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact hP.out.2.2 i hi⟩

theorem fn (hP : ParsePre S p n F R m0) (hS : 8 ≤ S) : Fn S 8 0 (G m0) rs m0 :=
  (fn0 hP hS).re (Nat.zero_le _) (by decide)

/-- The path is not in the result. -/
theorem path_off (hP : ParsePre S p n F R m0) : ∀ i < n, ¬ G m0 (p + BitVec.ofNat 64 i) := fun _ hi ↦
  not_inRange_of_apart hP.path.2.1 hP.out.2.1 (Or.symm hP.sepPath) (Hrk.inRange_at hP.path.2.1 hi)

theorem n_lt (hP : ParsePre S p n F R m0) : n < 2 ^ 64 := by
  rw [← hP.comps.len.2]
  exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)

end

section
variable [Host] {S k : Nat} {p : BitVec 64} {n F R : Nat} {m0 : MachineData}

/-- **The return**, the result written: its first word `z`, its tag `t`. -/
theorem fin {st st1 : MachineState} {c z t : Nat} (h : Regs S m0 st.data) {E : Env} {L : SState}
    {Rs : List (BitVec 64 × Nat)} (hE : EnvOf E st.data (regsOf 8 m0 [(reg m0 .rdi, 32)] Rs))
    (hm : Match E L st1.data) (h1 : In S 8 (G m0) rs kp m0 st1.data) (hx : exitChk L 8 rs kp = true)
    (hpc : st1.pc = Int64.ofBitVec ((Sym.load 0 8 8).eval E))
    (hl : LastComp n (lbe F R n (bts m0.dmem p)) (bts m0.dmem p) c z t) {vz vt : Sym}
    (hz : ∀ i < 8, findWrite 1 (0 + i) L.mem = some (vz, i)) (ez : (vz.eval E).toNat = z)
    (ht : ∀ i < 1, findWrite 1 (8 + i) L.mem = some (vt, i)) (et : (vt.eval E).toNat = t) (ht' : t < 256) :
    Goal S p n F R m0 st1 := by
  obtain ⟨h2, h3, h4⟩ := h.i.done hE hm h1 hx hpc
  have w1 := word_written hm (r := 1) (o := 0) (n := 8) (b := reg m0 .rdi) (sz := 32) (hE.at_ rfl) (by decide) hz
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have w2 := word_written hm (r := 1) (o := 8) (n := 1) (b := reg m0 .rdi) (sz := 32) (hE.at_ rfl) (by decide) ht
    (by rw [et]; exact ht')
  have h0 : reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi := BitVec.add_zero _
  rw [ez, h0] at w1
  rw [et] at w2
  exact ⟨h2, h3, h4, c, z, t, hl, w1, w2⟩

omit [Host] in
/-- The component's size, with its separator. -/
theorem Found.last {m : MachineData} {l c s t : Nat} (h : Found S p n l m0 c s m)
    (ht : t = tagOf (n - c) (bts m0.dmem p c) (bts m0.dmem p (c + 1))) :
    LastComp n l (bts m0.dmem p) c (n - c + s) t :=
  ⟨h.le, h.cn, h.sep.imp (fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩) fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩, h.nos, ht⟩

omit [Host] in
theorem Found.size_lt {m : MachineData} {l c s : Nat} (h : Found S p n l m0 c s m) (hn : n < 2 ^ 64) :
    n - c + s < 2 ^ 64 := by
  have h1 := h.sep
  have h2 := h.cn
  omega

/-- The two aliases of the component's start. -/
theorem Found.start {m : MachineData} {l c s : Nat} (h : Found S p n l m0 c s m) {E : Env}
    {regs : List (BitVec 64 × Nat)} (hE : EnvOf E m regs) {sz : Nat}
    (hr : regs[2]? = some (p + BitVec.ofNat 64 c, sz)) :
    AllOf (fun q : Sym × Nat × Int ↦ q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2)
      [(.bin .add .W64 (.reg .r8) (.reg .rax), 2, 0)] := by
  refine ⟨?_, trivial⟩
  show (Sym.bin .add .W64 (.reg .r8) (.reg .rax)).eval E = E.base 2 + 0#64
  rw [BitVec.add_zero, hE.base hr, add64, hE.regv, hE.regv, show m.regs.get64 .r8 = p from h.r8]
  exact congrArg (p + ·) (eq_ofNat h.rax)

/-- **A component of one byte.** -/
theorem at68 (hp : NativeRustcX64.Placed code k) (hP : ParsePre S p n F R m0) (hS : 8 ≤ S) {c s : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 68)) (h : Tail S p n (lbe F R n (bts m0.dmem p)) m0 c s st.data) (hc : n - c = 1) :
    Eventually (step1 Host.exe) (Goal S p n F R m0) st := by
  have hn := n_lt hP
  refine h.i.walk hp (fn hP hS) [(reg m0 .rdi, 32)] [(p + BitVec.ofNat 64 c, 1)] (fun r hr ↦ ?_)
    (List.pairwise_singleton _ _) (fun w hw r hr ↦ ?_) w68 0 [(1, 0, 32)] (by decide)
    ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun E hE ↦ ⟨h.rsp.trans (hE.ptr0 (r := 0) rfl).symm, h.rdi.trans (hE.ptr0 (r := 1) rfl).symm,
      h.rcx.trans (hE.ptr0 (r := 2) rfl).symm, trivial⟩) (fun E hE ↦ h.start hE rfl) (fun _ _ _ hw ↦ nomatch hw)
    (fun E hE q hq ↦ ?_) fun lf hlf E st1 hE ⟨hm, hc1, hpc1⟩ h1 hs ↦ ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨hP.out, Nat.succ_pos _⟩
    · exact ⟨hP.path.part (by omega) Nat.one_pos, Nat.one_pos⟩
  · rw [List.mem_singleton] at hw hr
    subst hw hr
    refine apart_of_off (Nat.succ_pos _) Nat.one_pos hP.out.2.1 (hP.path.part (by omega) Nat.one_pos).2.1
      fun i hi hin ↦ ?_
    obtain ⟨j, hj, he⟩ := inRange_off hin
    rw [addr_add] at he
    exact path_off hP _ (by omega) (he ▸ Hrk.inRange_at hP.out.2.1 hi)
  · have h2 := hE.lim (r := 1) rfl hq
    exact (Sym.inRange_iff hP.out.2.1).mpr (by omega)
  have hb := h.i.pathByte (fn hP hS) hP.path (path_off hP) hE (r := 2) rfl (o := 0) (i := c) (by omega)
  have hc2 := eq_val (env := E) (w := .W8) (a := .load 2 0 1) (b := .lit 46) (w8 hb (bt_lt _ _))
    (w8 (lit_toNat (by decide)) (by decide))
  have hz : ((Sym.bin .add .W64 (.reg .rdx) (.reg .rsi)).eval E).toNat = n - c + s :=
    add_val (hE.regN h.rdx) (hE.regN h.rsi) (h.size_lt hn)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- `.`
    have h2 := of_decide_eq_true (hc2.symm.trans hc1.1)
    refine .done _ (fin h.toRegs hE hm h1 (by decide) hpc1 (h.last (t := 255) ?_) (vz := .bin .add .W64 (.reg .rdx)
      (.reg .rsi))
      (vt := .un .trunc .W8 (.reg .r9)) (by decide) hz (by decide) ?_ (by decide))
    · exact (tagOf_none (.inr ⟨hc, h2⟩)).symm
    · show (ext .W8 (low .W8 ((Sym.reg .r9).eval E))).toNat = 255
      rw [hE.regv, h.r9]
      rfl
  · -- A name of one byte.
    have h2 := of_decide_eq_false (hc2.symm.trans hc1.1)
    refine .done _ (fin h.toRegs hE hm h1 (by decide) hpc1 (h.last (t := 9) ?_) (vz := .bin .add .W64 (.reg .rdx)
      (.reg .rsi))
      (vt := .un .trunc .W8 (.bin .merge .W8 (.reg .r9) (.lit 9))) (by decide) hz (by decide) ?_ (by decide))
    · exact (tagOf_name (fun h3 ↦ h3.elim (by omega) fun h3 ↦ h2 h3.2) (by omega)).symm
    · exact congrArg BitVec.toNat (trunc_merge _ _)

/-- **A component of two bytes.** -/
theorem at51 (hp : NativeRustcX64.Placed code k) (hP : ParsePre S p n F R m0) (hS : 8 ≤ S) {c s : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 51)) (h : Tail S p n (lbe F R n (bts m0.dmem p)) m0 c s st.data) (hc : n - c = 2) :
    Eventually (step1 Host.exe) (Goal S p n F R m0) st := by
  have hn := n_lt hP
  refine h.i.walk hp (fn hP hS) [(reg m0 .rdi, 32)] [(p + BitVec.ofNat 64 c, 2)] (fun r hr ↦ ?_)
    (List.pairwise_singleton _ _) (fun w hw r hr ↦ ?_) w51 0 [(1, 0, 32)] (by decide)
    ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun E hE ↦ ⟨h.rsp.trans (hE.ptr0 (r := 0) rfl).symm, h.rdi.trans (hE.ptr0 (r := 1) rfl).symm,
      h.rcx.trans (hE.ptr0 (r := 2) rfl).symm, trivial⟩) (fun E hE ↦ h.start hE rfl) (fun _ _ _ hw ↦ nomatch hw)
    (fun E hE q hq ↦ ?_) fun lf hlf E st1 hE ⟨hm, hc1, hpc1⟩ h1 hs ↦ ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨hP.out, Nat.succ_pos _⟩
    · exact ⟨hP.path.part (by omega) Nat.two_pos, Nat.two_pos⟩
  · rw [List.mem_singleton] at hw hr
    subst hw hr
    refine apart_of_off (Nat.succ_pos _) Nat.two_pos hP.out.2.1 (hP.path.part (by omega) Nat.two_pos).2.1
      fun i hi hin ↦ ?_
    obtain ⟨j, hj, he⟩ := inRange_off hin
    rw [addr_add] at he
    exact path_off hP _ (by omega) (he ▸ Hrk.inRange_at hP.out.2.1 hi)
  · have h2 := hE.lim (r := 1) rfl hq
    exact (Sym.inRange_iff hP.out.2.1).mpr (by omega)
  have hb0 := h.i.pathByte (fn hP hS) hP.path (path_off hP) hE (r := 2) rfl (o := 0) (i := c) (by omega)
  have hb1 := h.i.pathByte (fn hP hS) hP.path (path_off hP) hE (r := 2) rfl (o := 1) (i := c) (by omega)
  have e0 := ne_val (env := E) (w := .W8) (a := .load 2 0 1) (b := .lit 46) (w8 hb0 (bt_lt _ _))
    (w8 (lit_toNat (by decide)) (by decide))
  have e1 := ne_val (env := E) (w := .W8) (a := .load 2 1 1) (b := .lit 46) (w8 hb1 (bt_lt _ _))
    (w8 (lit_toNat (by decide)) (by decide))
  have hz : ((Sym.bin .add .W64 (.reg .rdx) (.reg .rsi)).eval E).toNat = n - c + s :=
    add_val (hE.regN h.rdx) (hE.regN h.rsi) (h.size_lt hn)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · -- The first byte is not `.`.
    have h2 := of_decide_eq_true (e0.symm.trans hc1.1)
    refine .done _ (fin h.toRegs hE hm h1 (by decide) hpc1 (h.last (t := 9) ?_) (vz := .bin .add .W64 (.reg .rdx)
      (.reg .rsi))
      (vt := .un .trunc .W8 (.bin .merge .W8 (.reg .r9) (.lit 9))) (by decide) hz (by decide) ?_ (by decide))
    · exact (tagOf_name (by omega) fun h3 ↦ h2 h3.2.1).symm
    · exact congrArg BitVec.toNat (trunc_merge _ _)
  · -- The second is not.
    have h2 := of_decide_eq_true (e1.symm.trans hc1.1)
    refine .done _ (fin h.toRegs hE hm h1 (by decide) hpc1 (h.last (t := 9) ?_) (vz := .bin .add .W64 (.reg .rdx)
      (.reg .rsi))
      (vt := .un .trunc .W8 (.bin .merge .W8 (.bin .merge .W8 (.reg .r9) (.lit 8)) (.lit 9))) (by decide) hz (by decide)
      ?_ (by decide))
    · exact (tagOf_name (by omega) fun h3 ↦ h2 h3.2.2).symm
    · exact congrArg BitVec.toNat (trunc_merge _ _)
  · -- `..`
    have h2 := Classical.not_not.mp (of_decide_eq_false (e1.symm.trans hc1.1))
    have h3 := Classical.not_not.mp (of_decide_eq_false (e0.symm.trans hc1.2.1))
    refine .done _ (fin h.toRegs hE hm h1 (by decide) hpc1 (h.last (t := 8) ?_) (vz := .bin .add .W64 (.reg .rdx)
      (.reg .rsi))
      (vt := .un .trunc .W8 (.bin .merge .W8 (.reg .r9) (.lit 8))) (by decide) hz (by decide) ?_ (by decide))
    · exact (tagOf_dots ⟨hc, h3, h2⟩).symm
    · exact congrArg BitVec.toNat (trunc_merge _ _)

/-- **The component is found**: its size and its tag. -/
theorem at43 (hp : NativeRustcX64.Placed code k) (hP : ParsePre S p n F R m0) (hS : 8 ≤ S) {c s : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 43)) (h : Found S p n (lbe F R n (bts m0.dmem p)) m0 c s st.data)
    (hdx : (reg st.data .rdx).toNat = n) : Eventually (step1 Host.exe) (Goal S p n F R m0) st := by
  have hn := n_lt hP
  have hcn := h.cn
  refine h.i.walk hp (fn hP hS) [(reg m0 .rdi, 32)] [] (fun r hr ↦ ?_)
    (List.pairwise_singleton _ _) (fun _ _ _ hr ↦ nomatch hr) w43 0 [(1, 0, 32)] (by decide)
    ⟨rfl, rfl, trivial⟩ rfl hpc
    (fun E hE ↦ ⟨h.rsp.trans (hE.ptr0 (r := 0) rfl).symm, h.rdi.trans (hE.ptr0 (r := 1) rfl).symm, trivial⟩)
    (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun E hE q hq ↦ ?_) fun lf hlf E st1 hE ⟨hm, hc1, hpc1⟩ h1 hs ↦ ?_
  · simp only [List.append_nil, List.mem_singleton] at hr
    subst hr
    exact ⟨hP.out, Nat.succ_pos _⟩
  · have h2 := hE.lim (r := 1) rfl hq
    exact (Sym.inRange_iff hP.out.2.1).mpr (by omega)
  have vax : ((Sym.reg .rax).eval E).toNat = c := hE.regN h.rax
  have vdx : ((Sym.reg .rdx).eval E).toNat = n := hE.regN hdx
  have vk : ((Sym.bin .sub .W64 (.reg .rdx) (.reg .rax)).eval E).toNat = n - c := sub_val vdx vax hcn
  have hz : ((Sym.bin .add .W64 (.bin .sub .W64 (.reg .rdx) (.reg .rax)) (.reg .rsi)).eval E).toNat = n - c + s :=
    add_val vk (hE.regN h.rsi) (h.size_lt hn)
  have e0 := eq_val (env := E) (w64 vdx) (w64 vax)
  have e1 := eq_val (env := E) (b := .lit 1) (w64 vk) (w64 (lit_toNat (by decide)))
  have e2 := ne_val (env := E) (b := .lit 2) (w64 vk) (w64 (lit_toNat (by decide)))
  -- The state at the last tests.
  have tail : ∀ L : SState, Match E L st1.data → L.reg .rsp = some (.ptr 0 0) → L.reg .rdi = some (.ptr 1 0) →
      L.reg .r8 = some (.reg .r8) → L.reg .rax = some (.reg .rax) → L.reg .rcx = some (.reg .rcx) →
      L.reg .rsi = some (.reg .rsi) → L.reg .rdx = some (.bin .sub .W64 (.reg .rdx) (.reg .rax)) →
      L.reg .r9 = some (.bin .merge .W8 (.reg .r9) (.lit 255)) →
      Tail S p n (lbe F R n (bts m0.dmem p)) m0 c s st1.data := fun L hm q1 q2 q3 q4 q5 q6 q7 q8 ↦
    { i := h1
      rsp := hE.ptrR hm (r := 0) rfl q1
      rdi := hE.ptrR hm (r := 1) rfl q2
      r8 := (hE.keepR hm q3).trans h.r8
      rax := hE.keepN hm q4 h.rax
      rcx := (hE.keepR hm q5).trans h.rcx
      rsi := hE.keepN hm q6 h.rsi
      le := h.le
      cn := h.cn
      sep := h.sep
      nos := h.nos
      rdx := by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ q7]; exact vk
      r9 := by
        rw [show reg st1.data .r9 = _ from hm.regs .r9 _ q8]
        exact low_merge _ _ }
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · -- An empty component.
    have h2 := of_decide_eq_true (e0.symm.trans hc1.1)
    refine .done _ (fin h.toRegs hE hm h1 (by decide) hpc1 (h.last (t := 255) ?_)
      (vz := .bin .add .W64 (.bin .sub .W64 (.reg .rdx) (.reg .rax)) (.reg .rsi))
      (vt := .un .trunc .W8 (.bin .merge .W8 (.reg .r9) (.lit 255))) (by decide) hz (by decide) ?_ (by decide))
    · exact (tagOf_none (.inl (by omega))).symm
    · exact congrArg BitVec.toNat (trunc_merge _ _)
  · -- One byte.
    exact at68 hp hP hS hpc1 (tail _ hm rfl rfl rfl rfl rfl rfl rfl rfl) (of_decide_eq_true (e1.symm.trans hc1.1))
  · -- Three bytes or more.
    have h2 := of_decide_eq_true (e2.symm.trans hc1.1)
    have h3 := of_decide_eq_false (e1.symm.trans hc1.2.1)
    have h4 := of_decide_eq_false (e0.symm.trans hc1.2.2.1)
    refine .done _ (fin h.toRegs hE hm h1 (by decide) hpc1 (h.last (t := 9) ?_)
      (vz := .bin .add .W64 (.bin .sub .W64 (.reg .rdx) (.reg .rax)) (.reg .rsi))
      (vt := .un .trunc .W8 (.bin .merge .W8 (.bin .merge .W8 (.reg .r9) (.lit 255)) (.lit 9))) (by decide) hz
      (by decide) ?_ (by decide))
    · exact (tagOf_name (by omega) (by omega)).symm
    · exact congrArg BitVec.toNat (trunc_merge _ _)
  · -- Two bytes.
    exact at51 hp hP hS hpc1 (tail _ hm rfl rfl rfl rfl rfl rfl rfl rfl)
      (Classical.not_not.mp (of_decide_eq_false (e2.symm.trans hc1.1)))

/-- **The search for the last separator.** -/
theorem at27 (hp : NativeRustcX64.Placed code k) (hP : ParsePre S p n F R m0) (hS : 8 ≤ S) (e : Nat) :
    ∀ st : MachineState, st.pc = Host.addrOf (k + 27) → Scan S p n (lbe F R n (bts m0.dmem p)) m0 e st.data →
      Eventually (step1 Host.exe) (Goal S p n F R m0) st := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
  intro st hpc h
  have hen := h.en
  refine h.i.walk hp (fn hP hS) [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w27 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ ⟨h.rsp.trans (hE.ptr0 (r := 0) rfl).symm, trivial⟩) (fun _ _ ↦ trivial)
    (fun _ _ _ hw ↦ nomatch hw) (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc1, hpc1⟩ h1 hs ↦ ?_
  have e0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r11) (.reg .r9)) (.lit 0)).eval E =
      decide (reg st.data .r11 + -reg st.data .rax = 0#64) := by
    rw [eq64, add64, hE.regv, hE.regv, show st.data.regs.get64 .r9 = _ from h.r9]
    rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- No separator.
    have h2 := (add_neg_zero _ _).mp (of_decide_eq_true (e0.symm.trans hc1.1))
    have h3 : e = lbe F R n (bts m0.dmem p) := by rw [← h.r11, h2, h.rax]
    refine at43 hp hP hS hpc1 (c := lbe F R n (bts m0.dmem p)) (s := 0)
      { i := h1
        rsp := hE.ptrR hm (r := 0) rfl rfl
        rdi := (hE.keepR hm rfl).trans h.rdi
        r8 := (hE.keepR hm rfl).trans h.r8
        rax := hE.keepN hm rfl h.rax
        rcx := (hE.keepR hm rfl).trans h.rcx
        rsi := hE.keepN hm rfl h.rsi
        le := Nat.le_refl _
        cn := by omega
        sep := .inl ⟨rfl, rfl⟩
        nos := fun i hi ↦ h.nos i (by omega) } (hE.keepN hm rfl h.rdx)
  -- The byte `e - 1`.
  have h2 : ¬ reg st.data .r11 = reg st.data .rax := fun h3 ↦
    of_decide_eq_false (e0.symm.trans hc1.1) ((add_neg_zero _ _).mpr h3)
  have h3 : lbe F R n (bts m0.dmem p) < e := by
    refine Nat.lt_of_le_of_ne h.le fun h3 ↦ h2 (BitVec.eq_of_toNat_eq ?_)
    rw [h.r11, h.rax, h3]
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have r10 : reg st1.data .r10 = reg st.data .r11 := (hm.regs .r10 _ rfl).trans (hE.regv .r11)
  have r11 : (reg st1.data .r11).toNat = e' := by
    rw [show reg st1.data .r11 = _ from hm.regs .r11 _ rfl, add64, hE.regv]
    show (reg st.data .r11 + BitVec.ofNat 64 ones).toNat = e'
    rw [ofNat_ones (N := ones) (by decide)]
    exact dec_toNat h.r11
  have r10n : (reg st1.data .r10).toNat = e' + 1 := by rw [r10]; exact h.r11
  have hsp : reg st1.data .rsp = fr 8 m0 := hE.ptrR hm (r := 0) rfl rfl
  have hdi : reg st1.data .rdi = reg m0 .rdi := (hE.keepR hm rfl).trans h.rdi
  have h8 : reg st1.data .r8 = p := (hE.keepR hm rfl).trans h.r8
  have hax : reg st1.data .rax = reg st.data .rax := hE.keepR hm rfl
  have hcx : reg st1.data .rcx = reg st.data .rcx := hE.keepR hm rfl
  have hsi : reg st1.data .rsi = reg st.data .rsi := hE.keepR hm rfl
  have hdx : reg st1.data .rdx = reg st.data .rdx := hE.keepR hm rfl
  have h9 : reg st1.data .r9 = -reg st1.data .rax := by rw [hax]; exact (hE.keepR hm rfl).trans h.r9
  clear hm hc1 hs e0 hE
  refine h1.walk hp (fn hP hS) [] [(p + BitVec.ofNat 64 e', 1)] (fun r hr ↦ ?_) .nil (fun _ hr ↦ nomatch hr) w33 0 []
    (by decide) ⟨rfl, rfl, trivial⟩ rfl hpc1 (fun E hE ↦ ⟨hsp.trans (hE.ptr0 (r := 0) rfl).symm, trivial⟩)
    (fun E hE ↦ ⟨?_, trivial⟩) (fun _ _ _ hw ↦ nomatch hw) (fun _ _ _ hq ↦ absurd hq inLim_nil)
    fun lf hlf E st2 hE ⟨hm, hc1, hpc2⟩ h2' hs ↦ ?_
  · simp only [List.nil_append, List.mem_singleton] at hr
    subst hr
    exact ⟨hP.path.part (by omega) Nat.one_pos, Nat.one_pos⟩
  · show (Sym.bin .add .W64 (.bin .add .W64 (.reg .r8) (.reg .r10)) (.lit ones)).eval E = E.base 1 + 0#64
    rw [BitVec.add_zero, hE.base (r := 1) rfl, add64, add64, hE.regv, hE.regv, show st1.data.regs.get64 .r8 = p from h8]
    show p + reg st1.data .r10 + BitVec.ofNat 64 ones = _
    rw [ofNat_ones (N := ones) (by decide)]
    exact before p r10n
  have hb := h1.pathByte (fn hP hS) hP.path (path_off hP) hE (r := 1) rfl (o := 0) (i := e') (by omega)
  have e1 := ne_val (env := E) (w := .W8) (a := .load 1 0 1) (b := .lit 47) (w8 hb (bt_lt _ _))
    (w8 (lit_toNat (by decide)) (by decide))
  have va : (Sym.bin .add .W64 (.bin .add .W64 (.bin .sub .W64 (.bin .add .W64 (.reg .r9) (.reg .r10)) (.lit 1))
      (.lit 1)) (.reg .rax)).eval E = reg st1.data .r10 := by
    rw [add64, add64, sub64, add64, hE.regv, hE.regv, hE.regv, show st1.data.regs.get64 .r9 = _ from h9]
    exact neg_add_back _ _
  have e2 := above_val (env := E) (w := .W64) (w64 ((congrArg BitVec.toNat va).trans r10n))
    (w64 (a := .reg .rdx) (hE.regN ((congrArg BitVec.toNat hdx).trans h.rdx)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · -- Not a separator.
    have h4 := of_decide_eq_true (e1.symm.trans hc1.1)
    refine ih e' (Nat.lt_succ_self _) st2 hpc2
      { i := h2'
        rsp := hE.ptrR hm (r := 0) rfl rfl
        rdi := (hE.keepR hm rfl).trans hdi
        r8 := (hE.keepR hm rfl).trans h8
        rdx := hE.keepN hm rfl ((congrArg BitVec.toNat hdx).trans h.rdx)
        rax := hE.keepN hm rfl ((congrArg BitVec.toNat hax).trans h.rax)
        rcx := ((hE.keepR hm rfl).trans hcx).trans h.rcx
        rsi := hE.keepN hm rfl ((congrArg BitVec.toNat hsi).trans h.rsi)
        r9 := ((hE.keepR hm rfl).trans h9).trans (congrArg (-·) (hE.keepR hm rfl).symm)
        r11 := hE.keepN hm rfl r11
        le := by omega
        en := by omega
        nos := fun i hi hi' ↦ ?_ }
    by_cases h5 : i = e'
    · subst h5
      exact h4
    · exact h.nos i (by omega) hi'
  · -- The slice check holds.
    have h4 := of_decide_eq_true (e2.symm.trans hc1.1)
    omega
  · -- The separator.
    have h4 := Classical.not_not.mp (of_decide_eq_false (e1.symm.trans hc1.2.1))
    have hax2 : reg st2.data .rax = reg st1.data .r10 := (hm.regs .rax _ rfl).trans va
    refine at43 hp hP hS hpc2 (c := e' + 1) (s := 1)
      { i := h2'
        rsp := hE.ptrR hm (r := 0) rfl rfl
        rdi := (hE.keepR hm rfl).trans hdi
        r8 := (hE.keepR hm rfl).trans h8
        rax := by rw [hax2]; exact r10n
        rcx := by
          rw [show reg st2.data .rcx = _ from hm.regs .rcx _ rfl, add64, va, hE.regv,
            show st1.data.regs.get64 .r8 = p from h8]
          exact congrArg (p + ·) (eq_ofNat r10n)
        rsi := by rw [show reg st2.data .rsi = _ from hm.regs .rsi _ rfl]; exact lit_toNat (by decide)
        le := by omega
        cn := hen
        sep := .inr ⟨h3, h4, rfl⟩
        nos := h.nos } (hE.keepN hm rfl ((congrArg BitVec.toNat hdx).trans h.rdx))

end

end

end ProverAsm.Runtime.Topo.PathBack.Parse
