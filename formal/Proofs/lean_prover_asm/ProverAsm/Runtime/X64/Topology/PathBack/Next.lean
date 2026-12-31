module

public import ProverAsm.Runtime.X64.Topology.PathBack.NextBase
public import ProverAsm.Heavy
-- The registers' indices, and the walks' states, which this file unfolds.
import all Kraken.X64.Semantics
import all ProverAsm.Runtime.X64.Topology.PathBack.NextWalks

/-!
# `Components::next_back` meets its contract

With a root (`at40`) and without one (`at114`) the function cuts components that are none off the path's end until it
finds one or only the start is left: `at104` returns the root, `start` a first `.` or nothing. Each round cuts a byte or
more, `LastComp.pos`. No failed check and no unreachable state is reached.
-/

namespace ProverAsm.Runtime.Topo.PathBack.Next

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Runtime.PathNextBack (code jumpTargets)

@[expose] public section

/-- **The loop with a root**: `len` bytes left, the root among them. -/
structure Lr (S : Nat) (p : BitVec 64) (n : Nat) (m0 : MachineData) (len : Nat) (m : MachineData) : Prop
    extends Bd S p n 1 m0 len m where
  r15 : (reg m .r15).toNat = len
  r12 : reg m .r12 = fr 128 m0 + 16#64
  r13 : (reg m .r13).toNat = 1
  pos : 1 ≤ len

/-- **The loop without a root.** -/
structure Ld (S : Nat) (p : BitVec 64) (n : Nat) (m0 : MachineData) (len : Nat) (m : MachineData) : Prop
    extends Bd S p n 0 m0 len m where
  r12 : (reg m .r12).toNat = len
  r8 : reg m .r8 = p
  rdi : reg m .rdi = fr 128 m0 + 16#64

/-- **The call in the loop without a root.** -/
structure Cl (S : Nat) (p : BitVec 64) (n : Nat) (m0 : MachineData) (len : Nat) (m : MachineData) : Prop where
  i : In S 128 (NextG m0) rs kp m0 m
  cp : Cp m0 p len 0 m
  cut : Cut n (bts m0.dmem p) len
  rsp : reg m .rsp = fr 128 m0
  rbp : reg m .rbp = fr 128 m0 + 120#64
  rbx : reg m .rbx = reg m0 .rdi
  r14 : reg m .r14 = reg m0 .rsi
  rdi : reg m .rdi = fr 128 m0 + 16#64
  rsi : reg m .rsi = reg m0 .rsi
  r13 : reg m .r13 = fr 128 m0 + 16#64
  r12 : (reg m .r12).toNat = len
  spill : WordAt m.dmem (fr 128 m0 + BitVec.ofNat 64 8) 8 p.toNat

end

public section

section
variable {S S0 : Nat} {p : BitVec 64} {n len R : Nat} {m0 m : MachineData}

/-- The tag, in the word that the function loads and copies. -/
theorem tag_val [Kraken.Labels] (F' : Fn S 128 80 (NextG m0) rs m0) (h : In S 128 (NextG m0) rs kp m0 m) {E : Env}
    {Rs : List (BitVec 64 × Nat)} (hE : EnvOf E m (regsOf 128 m0 (outs m0) Rs)) {t : Nat}
    (ht : WordAt m.dmem (fr 128 m0 + BitVec.ofNat 64 24) 1 t) : ((Sym.load 0 24 8).eval E).toNat % 256 = t := by
  have h1 := wordAt_self (h.frame F' (o := 24) (n := 8) (by decide))
  rw [hE.loadN (r := 0) rfl h1 (Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide))]
  exact word_head h1 ht

theorem word_lt {d : DataMem} {a : BitVec 64} {z : Nat} (h : WordAt d a 8 z) : z < 2 ^ 64 := by
  rw [← h.2]
  exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)

theorem byte_lt {d : DataMem} {a : BitVec 64} {t : Nat} (h : WordAt d a 1 t) : t < 256 := by
  rw [← h.2]
  exact wordOf_lt_pow _ _ 1

/-- The entry's test for a finished iterator fails: neither state is `3`, and the front's is below the back's. -/
theorem no_end [Kraken.Labels] {env : Env} (u v : Sym) :
    ((Sym.bin .or .W8 (.bin .merge .W8 (.bin .merge .W8 u (.lit 0)) (.lit 0)) (.bin .merge .W8 (.bin .merge .W8 v
      (.lit 0))
      (.bin .or .W8 (.bin .merge .W8 v (.lit 0)) (.bin .merge .W8 u (.lit 0))))).eval env).toNat % 2 ^ Width.W8.bits =
      0 := by
  show (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 (u.eval env) (BitVec.ofNat 64 0))
    (BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (BinOp.apply .merge .W8 (v.eval env) (BitVec.ofNat 64 0))
        (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (v.eval env) (BitVec.ofNat 64 0))
          (BinOp.apply .merge .W8 (u.eval env) (BitVec.ofNat 64 0))))).toNat % 2 ^ Width.W8.bits = 0
  rw [← toNat_low .W8]
  simp only [low_or, low_merge]
  rfl

end

section
variable [Host] {S S0 k : Nat} {p : BitVec 64} {n len R : Nat} {m0 : MachineData}

/-! ### With a root -/

/-- **The root alone is left**: it is the result. -/
theorem at104 (hp : NativeRustcX64.Placed code k) (hP : NextPre S p n 1 m0) (hS : 128 ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 104)) (h : Bd S p n 1 m0 1 st.data) (h15 : (reg st.data .r15).toNat = 1) :
    Eventually (step1 Host.exe) (Goal S p n 1 m0) st := by
  refine h.toBs.walk hp hP hS [] (fun _ hr ↦ nomatch hr) [] w104 0 (by decide) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun _ _ ↦ trivial) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 ↦ ?_
  have v15 : ((Sym.reg .r15).eval E).toNat = 1 := hE.regN h15
  have e0 := ult_val (env := E) (w := .W64) (b := .lit 1) (w64 v15) (w64 (lit_toNat (by decide)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact absurd (of_decide_eq_true (e0.symm.trans hc.1)) (by decide)
  · refine at261 hp hP hS hpc1 (Bs.leaf hE hm h1 rfl rfl rfl rfl) (n' := 0) (t := 6)
      (h.cp.cut hE hm (v := .bin .sub .W64 (.reg .r15) (.lit 1)) (by decide) (by decide)
        (sub_val v15 (lit_toNat (by decide)) (Nat.le_refl 1)))
      ⟨Nat.zero_le _, fun _ i hi ↦ ?_, .inr (.inl rfl), fun s h2 h3 h4 h5 ↦
        (h.cut.short (Nat.le_refl 1) h2 h3 h4 h5).elim, fun h8 h9 ↦ (h.cut.short_one (Nat.le_refl 1) h8 h9).elim,
        fun _ ↦ .inl rfl⟩ ?_
    · by_cases h2 : i = 0
      · subst h2
        exact .inl (hP.slash rfl).2
      · exact h.cut.dots i (by omega) hi
    · rw [show reg st1.data .rcx = _ from hm.regs .rcx _ rfl]
      exact merge_mod (lit8 (by decide) (by decide))

/-- **The loop.** -/
theorem at40 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hP : NextPre S p n 1 m0) (hS : 128 + S0 ≤ S) (len : Nat) :
    ∀ st : MachineState, st.pc = Host.addrOf (k + 40) → Lr S p n m0 len st.data →
      Eventually (step1 Host.exe) (Goal S p n 1 m0) st := by
  have hS' : 128 ≤ S := Nat.le_trans (Nat.le_add_right 128 S0) hS
  have F' := fn hP hS'
  induction len using Nat.strongRecOn with
  | ind len ih =>
  intro st hpc h
  have hl : lbe 1 1 len (bts m0.dmem p) = 1 := by
    unfold lbe
    rw [ite_eq_left (by decide), ite_eq_right Nat.one_ne_zero]
  refine h.toBs.walk hp hP hS' [] (fun _ hr ↦ nomatch hr) [] w40 47 (by decide) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun _ _ ↦ trivial) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 ↦ ?_
  have e0 := be_val (env := E) (w := .W64) (a := .reg .r15) (b := .reg .r13) (w64 (hE.regN h.r15))
    (w64 (hE.regN h.r13))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have h2 := of_decide_eq_true (e0.symm.trans hc.1)
    have h3 := h.pos
    obtain rfl : len = 1 := by omega
    exact at104 hp hP hS' hpc1 ⟨Bs.leaf hE hm h1 rfl rfl rfl rfl, h.cp.leaf hE hm (by decide), h.cut⟩
      (hE.keepN hm rfl h.r15)
  have h2 := of_decide_eq_false (e0.symm.trans hc.1)
  have hb : lbe 1 1 len (bts m0.dmem p) < len := by omega
  refine parse_call hC hP hS h1 (h.cp.leaf hE hm (by decide)) h.cut.le (hE.ptrR hm (r := 0) rfl rfl)
    (((hm.regs .rdi _ rfl).trans (hE.regv .r12)).trans h.r12) (hE.ptrR hm (r := 2) rfl rfl) hb hpc1
    fun st2 c z t hpc2 h3 hsp2 hsv hc2 hz h5 h6 _ ↦ ?_
  have hB : Bs S m0 st2.data := ⟨h3, hsp2,
    (hsv.1 .rbp rfl).trans ((hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 120) rfl rfl)),
    (hsv.1 .rbx rfl).trans (hE.ptrR hm (r := 1) rfl rfl), (hsv.1 .r14 rfl).trans (hE.ptrR hm (r := 2) rfl rfl)⟩
  have h15 : (reg st2.data .r15).toNat = len :=
    (congrArg BitVec.toNat (hsv.1 .r15 rfl)).trans (hE.keepN hm rfl h.r15)
  have h12 : reg st2.data .r12 = fr 128 m0 + 16#64 := (hsv.1 .r12 rfl).trans ((hE.keepR hm rfl).trans h.r12)
  have h13 : (reg st2.data .r13).toNat = 1 :=
    (congrArg BitVec.toNat (hsv.1 .r13 rfl)).trans (hE.keepN hm rfl h.r13)
  clear hm hc hE e0
  have hsize := hz.size
  rw [hl] at hsize hz
  refine hB.walk hp hP hS' [] (fun _ hr ↦ nomatch hr) [] w47 0 (by decide) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc2
    (fun _ _ ↦ trivial) fun lf hlf E st3 hE ⟨hm, hc, hpc3⟩ h7 ↦ ?_
  have v15 : ((Sym.reg .r15).eval E).toNat = len := hE.regN h15
  have vz : ((Sym.load 0 16 8).eval E).toNat = z := hE.loadN (r := 0) rfl h5 (word_lt h5)
  have vt := tag_val F' h3 hE h6
  have vd : ((Sym.bin .sub .W64 (.reg .r15) (.load 0 16 8)).eval E).toNat = len - z := sub_val v15 vz (by omega)
  have e1 := ult_val (env := E) (w := .W64) (w64 v15) (w64 vz)
  have e2 := eq_val (env := E) (w := .W8) (b := .lit 18446744073709551615)
    (w8 (byte0_val (w := .W64) vt) (byte_lt h6)) (lit8 (x := 255) (by decide) (by decide))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · have h8 := of_decide_eq_true (e1.symm.trans hc.1)
    omega
  · have h8 := of_decide_eq_true (e2.symm.trans hc.1)
    subst h8
    have h9 := hz.pos (by omega)
    refine ih (len - z) (by omega) st3 hpc3
      { i := h7
        rsp := (Bs.leaf hE hm h7 rfl rfl rfl rfl).rsp
        rbp := (Bs.leaf hE hm h7 rfl rfl rfl rfl).rbp
        rbx := (Bs.leaf hE hm h7 rfl rfl rfl rfl).rbx
        r14 := (Bs.leaf hE hm h7 rfl rfl rfl rfl).r14
        cp := hc2.cut hE hm (v := .bin .sub .W64 (.reg .r15) (.load 0 16 8)) (by decide) (by decide) vd
        cut := h.cut.step hz (Nat.le_refl 1)
        r15 := ?_
        r12 := (hE.keepR hm rfl).trans h12
        r13 := hE.keepN hm rfl h13
        pos := by omega }
    rw [show reg st3.data .r15 = _ from hm.regs .r15 _ rfl]
    exact vd
  · have h8 := of_decide_eq_false (e2.symm.trans hc.1)
    exact at263 hp hP hS' hpc3 (Bs.leaf hE hm h7 rfl rfl rfl rfl)
      (hc2.cut hE hm (v := .bin .sub .W64 (.reg .r15) (.load 0 16 8)) (by decide) (by decide) vd)
      (h.cut.found hz (Nat.le_refl 1) (fun _ ↦ by rw [(hP.slash rfl).2]; decide) h8) (out_copied hE hm vt (by decide))

/-! ### Without a root -/

/-- **A first `.` alone is left**: it is the result. -/
theorem at215 (hp : NativeRustcX64.Placed code k) (hP : NextPre S p n 0 m0) (hS : 128 ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 215)) (h : Ld S p n m0 1 st.data) (hd : bts m0.dmem p 0 = 46) :
    Eventually (step1 Host.exe) (Goal S p n 0 m0) st := by
  have hn := h.cut.le
  refine h.toBs.walk hp hP hS [(p, 1)] (path_reg hP Nat.one_pos hn) [(.r8, .ptr 3 0)] w215 247 (by decide)
    ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl hpc (fun E hE ↦ ⟨h.r8.trans (hE.ptr0 (r := 3) rfl).symm, trivial⟩)
    fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 ↦ ?_
  have v12 : ((Sym.reg .r12).eval E).toNat = 1 := hE.regN h.r12
  have b0 := h.i.pathByte (fn hP hS) hP.path (path_out hP) hE (r := 3) (i := 0) (o := 0) (sz := 1)
    (by rw [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _]; rfl) (by omega)
  have e0 := eq_val (env := E) (w := .W8) (b := .lit 46) (w8 b0 (bt_lt _ _)) (w8 (lit_toNat (by decide)) (by decide))
  have e1 := ult_val (env := E) (w := .W64) (b := .lit 1) (w64 v12) (w64 (lit_toNat (by decide)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · refine at261 hp hP hS hpc1 (Bs.leaf hE hm h1 rfl rfl rfl rfl) (n' := 0) (t := 7)
      (h.cp.cut hE hm (v := .bin .sub .W64 (.reg .r12) (.lit 1)) (by decide) (by decide)
        (sub_val v12 (lit_toNat (by decide)) (Nat.le_refl 1)))
      ⟨Nat.zero_le _, fun h2 ↦ by omega, .inr (.inr ⟨by decide, by decide, hn⟩), fun s h2 h3 h4 h5 ↦
        (h.cut.short (Nat.le_refl 1) h2 h3 h4 h5).elim, fun h8 h9 ↦ (h.cut.short_one (Nat.le_refl 1) h8 h9).elim,
        fun _ ↦ .inl rfl⟩ ?_
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ rfl]
    exact merge_mod (lit8 (by decide) (by decide))
  · have h2 : decide ((1 : Nat) < 1) = true := by
      have h3 : (!(SBool.cmp .ult .W64 (.reg .r12) (.lit 1)).eval E) = false := hc.1
      rw [e1] at h3
      exact absurd h3 (by decide)
    exact absurd h2 (by decide)
  · exact absurd hd (of_decide_eq_false (e0.symm.trans hc.1))

/-- **Only what does not count is left**: a first `.`, or nothing. -/
theorem start (hp : NativeRustcX64.Placed code k) (hP : NextPre S p n 0 m0) (hS : 128 ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 114)) (h : Ld S p n m0 len st.data) (hax : (reg st.data .rax).toNat % 256 = 1)
    (h1 : len ≤ 1) (hd : len = 1 → bts m0.dmem p 0 = 46) :
    Eventually (step1 Host.exe) (Goal S p n 0 m0) st := by
  refine h.toBs.walk hp hP hS [] (fun _ hr ↦ nomatch hr) [] w114 150 (by decide) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun _ _ ↦ trivial) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h2 ↦ ?_
  have v12 : ((Sym.reg .r12).eval E).toNat = len := hE.regN h.r12
  have vax : ((Sym.reg .rax).eval E).toNat % 256 = 1 := by rw [hE.regv]; exact hax
  have e0 := eq_val (env := E) (w := .W8) (a := .reg .rax) (b := .lit 1) vax (w8 (lit_toNat (by decide)) (by decide))
  have e1 := eq_val (env := E) (w := .W64) (b := .lit 0) (w64 (and_self_toNat v12)) (w64 (lit_toNat (by decide)))
  have e2 := ne_val (env := E) (w := .W64) (b := .lit 1) (w64 v12) (w64 (lit_toNat (by decide)))
  have dead : (SBool.cmp .eq .W8 (.reg .rax) (.lit 1)).eval E = false → False := fun h3 ↦
    absurd rfl (of_decide_eq_false (e0.symm.trans h3))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h3 := of_decide_eq_true (e1.symm.trans hc.1)
    subst h3
    refine at261 hp hP hS hpc1 (Bs.leaf hE hm h2 rfl rfl rfl rfl) (n' := 0) (t := 255) (h.cp.leaf hE hm (by decide))
      ⟨Nat.zero_le _, fun _ i hi ↦ h.cut.dots i (Nat.zero_le _) hi, .inl rfl, fun s h3 h4 h5 h6 ↦
        (h.cut.short (Nat.zero_le 1) h3 h4 h5 h6).elim, fun h8 h9 ↦ (h.cut.short_one (Nat.zero_le 1) h8 h9).elim, fun _ ↦ .inl rfl⟩ ?_
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ rfl]
    exact merge_mod (lit8 (by decide) (by decide))
  · have h3 := of_decide_eq_true (e2.symm.trans hc.1)
    have h4 := of_decide_eq_false (e1.symm.trans hc.2.1)
    omega
  · have h3 := Classical.not_not.mp (of_decide_eq_false (e2.symm.trans hc.1))
    subst h3
    exact at215 hp hP hS hpc1
      ⟨⟨Bs.leaf hE hm h2 rfl rfl rfl rfl, h.cp.leaf hE hm (by decide), h.cut⟩, hE.keepN hm rfl h.r12,
        (hE.keepR hm rfl).trans h.r8, (hE.keepR hm rfl).trans h.rdi⟩ (hd rfl)
  · exact (dead hc.2.1).elim
  · exact (dead hc.2.2.2.1).elim
  · exact (dead hc.2.2.2.1).elim
  · exact (dead hc.2.2.2.1).elim
  · exact (dead hc.2.2.2.1).elim

/-- **The call and its answer**; `IH` the loop on a shorter path. -/
theorem call0 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hP : NextPre S p n 0 m0) (hS : 128 + S0 ≤ S)
    (IH : ∀ len' < len, ∀ st : MachineState, st.pc = Host.addrOf (k + 114) → Ld S p n m0 len' st.data →
      (reg st.data .rax).toNat % 256 = 2 → Eventually (step1 Host.exe) (Goal S p n 0 m0) st)
    {st1 : MachineState} {E1 : Env} (hpc1 : Stop.Ok E1 k st1 (.call parseLabel 150)) (h : Cl S p n m0 len st1.data)
    (hb : lbe 1 0 len (bts m0.dmem p) < len) : Eventually (step1 Host.exe) (Goal S p n 0 m0) st1 := by
  have hS' : 128 ≤ S := Nat.le_trans (Nat.le_add_right 128 S0) hS
  have F' := fn hP hS'
  have hl : lbe 1 0 len (bts m0.dmem p) ≤ 1 := by
    rw [lbe_dot (by decide)]
    split <;> decide
  refine parse_call hC hP hS h.i h.cp h.cut.le h.rsp h.rdi h.rsi hb hpc1
    fun st2 c z t hpc2 h3 hsp2 hsv hc2 hz h5 h6 hk ↦ ?_
  have h8 := hk _ h.spill
  have hB : Bs S m0 st2.data := ⟨h3, hsp2, (hsv.1 .rbp rfl).trans h.rbp, (hsv.1 .rbx rfl).trans h.rbx,
    (hsv.1 .r14 rfl).trans h.r14⟩
  have h12 : (reg st2.data .r12).toNat = len := (congrArg BitVec.toNat (hsv.1 .r12 rfl)).trans h.r12
  have h13 : reg st2.data .r13 = fr 128 m0 + 16#64 := (hsv.1 .r13 rfl).trans h.r13
  have hsize := hz.size
  refine hB.walk hp hP hS' [] (fun _ hr ↦ nomatch hr) [] w150 0 (by decide) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc2
    (fun _ _ ↦ trivial) fun lf hlf E st3 hE ⟨hm, hc, hpc3⟩ h7 ↦ ?_
  have v12 : ((Sym.reg .r12).eval E).toNat = len := hE.regN h12
  have vz : ((Sym.load 0 16 8).eval E).toNat = z := hE.loadN (r := 0) rfl h5 (word_lt h5)
  have vt := tag_val F' h3 hE h6
  have vd : ((Sym.bin .sub .W64 (.reg .r12) (.load 0 16 8)).eval E).toNat = len - z := sub_val v12 vz (by omega)
  have e1 := ult_val (env := E) (w := .W64) (w64 v12) (w64 vz)
  have e2 := ne_val (env := E) (w := .W8) (b := .lit 18446744073709551615)
    (w8 (byte0_val (w := .W64) vt) (byte_lt h6)) (lit8 (x := 255) (by decide) (by decide))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · have h9 := of_decide_eq_true (e1.symm.trans hc.1)
    omega
  · have h9 := of_decide_eq_true (e2.symm.trans hc.1)
    exact at263 hp hP hS' hpc3 (Bs.leaf hE hm h7 rfl rfl rfl rfl)
      (hc2.cut hE hm (v := .bin .sub .W64 (.reg .r12) (.load 0 16 8)) (by decide) (by decide) vd)
      (h.cut.found hz hl (lbe_ascii (Nat.zero_le 1) fun h ↦ absurd h (by decide)) h9) (out_copied hE hm vt (by decide))
  · have h9 := Classical.not_not.mp (of_decide_eq_false (e2.symm.trans hc.1))
    subst h9
    have h10 := hz.pos hb
    refine IH (len - z) (by omega) st3 hpc3
      ⟨⟨Bs.leaf hE hm h7 rfl rfl rfl rfl,
        hc2.cut hE hm (v := .bin .sub .W64 (.reg .r12) (.load 0 16 8)) (by decide) (by decide) vd,
        h.cut.step hz hl⟩, ?_, ?_, ?_⟩ ?_
    · rw [show reg st3.data .r12 = _ from hm.regs .r12 _ rfl]
      exact vd
    · refine (hm.regs .r8 _ rfl).trans ?_
      rw [hE.load (r := 0) rfl h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact ((hm.regs .rdi _ rfl).trans (hE.regv .r13)).trans h13
    · rw [show reg st3.data .rax = _ from hm.regs .rax _ rfl]
      exact merge_mod (lit8 (by decide) (by decide))

/-- The call's state, from a leaf that spilled the path's address `v`. -/
theorem Cl.of {E : Env} {st st1 : MachineState} {Rs : List (BitVec 64 × Nat)}
    (hE : EnvOf E st.data (regsOf 128 m0 (outs m0) Rs)) (h : Ld S p n m0 len st.data) {L : SState}
    (hm : Match E L st1.data) (h1 : In S 128 (NextG m0) rs kp m0 st1.data) {v : Sym} (hv : v.eval E = p)
    (q1 : L.reg .rsp = some (.ptr 0 0)) (q2 : L.reg .rbp = some (.ptr 0 120)) (q3 : L.reg .rbx = some (.ptr 1 0))
    (q4 : L.reg .r14 = some (.ptr 2 0)) (q5 : L.reg .rdi = some (.reg .rdi)) (q6 : L.reg .rsi = some (.ptr 2 0))
    (q7 : L.reg .r13 = some (.reg .rdi)) (q8 : L.reg .r12 = some (.reg .r12))
    (hw : ((List.range 59).all fun i ↦ i == 57 || findWrite 2 i L.mem == none) = true)
    (hs : ∀ i < 8, findWrite 0 (8 + i) L.mem = some (v, i)) : Cl S p n m0 len st1.data where
  i := h1
  cp := h.cp.leaf hE hm hw
  cut := h.cut
  rsp := hE.ptrR hm (r := 0) rfl q1
  rbp := (hm.regs .rbp _ q2).trans (hE.ptr (r := 0) (o := 120) rfl rfl)
  rbx := hE.ptrR hm (r := 1) rfl q3
  r14 := hE.ptrR hm (r := 2) rfl q4
  rdi := (hE.keepR hm q5).trans h.rdi
  rsi := hE.ptrR hm (r := 2) rfl q6
  r13 := ((hm.regs .r13 _ q7).trans (hE.regv .rdi)).trans h.rdi
  r12 := hE.keepN hm q8 h.r12
  spill := by
    have h2 := word_written hm (r := 0) (o := 8) (n := 8) (b := fr 128 m0) (sz := 136) (hE.at_ rfl) (by decide) hs
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
    rwa [hv] at h2

/-- **The loop**: the test of a first `.`, then the call. -/
theorem at114 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hP : NextPre S p n 0 m0) (hS : 128 + S0 ≤ S) (len : Nat) :
    ∀ st : MachineState, st.pc = Host.addrOf (k + 114) → Ld S p n m0 len st.data →
      (reg st.data .rax).toNat % 256 = 2 → Eventually (step1 Host.exe) (Goal S p n 0 m0) st := by
  have hS' : 128 ≤ S := Nat.le_trans (Nat.le_add_right 128 S0) hS
  have F' := fn hP hS'
  have hp0 : p + BitVec.ofNat 64 0 = p := BitVec.add_zero _
  induction len using Nat.strongRecOn with
  | ind len ih =>
  intro st hpc h hax
  have hn := h.cut.le
  have keep : ∀ {st st1 : MachineState} {E : Env} {Rs : List (BitVec 64 × Nat)} {L : SState},
      Ld S p n m0 len st.data → EnvOf E st.data (regsOf 128 m0 (outs m0) Rs) → Match E L st1.data →
      In S 128 (NextG m0) rs kp m0 st1.data → L.reg .rsp = some (.ptr 0 8) → L.reg .rbp = some (.ptr 0 120) →
      L.reg .rbx = some (.ptr 1 0) → L.reg .r14 = some (.ptr 2 0) → L.reg .r12 = some (.reg .r12) →
      reg st1.data .r8 = p → L.reg .rdi = some (.reg .rdi) →
      ((List.range 59).all fun i ↦ i == 57 || findWrite 2 i L.mem == none) = true → Ld S p n m0 len st1.data :=
    fun h hE hm h1 q1 q2 q3 q4 q5 q6 q7 q8 ↦
      ⟨⟨Bs.leaf hE hm h1 q1 q2 q3 q4, h.cp.leaf hE hm q8, h.cut⟩, hE.keepN hm q5 h.r12, q6,
        (hE.keepR hm q7).trans h.rdi⟩
  refine h.toBs.walk hp hP hS' [] (fun _ hr ↦ nomatch hr) [] w114 150 (by decide) ⟨rfl, rfl, rfl, trivial⟩ rfl hpc
    (fun _ _ ↦ trivial) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h2 ↦ ?_
  have v12 : ((Sym.reg .r12).eval E).toNat = len := hE.regN h.r12
  have vax : ((Sym.reg .rax).eval E).toNat % 256 = 2 := by rw [hE.regv]; exact hax
  have e0 := eq_val (env := E) (w := .W8) (a := .reg .rax) (b := .lit 1) vax (w8 (lit_toNat (by decide)) (by decide))
  have dead : (SBool.cmp .eq .W8 (.reg .rax) (.lit 1)).eval E = true → False := fun h3 ↦
    absurd (of_decide_eq_true (e0.symm.trans h3)) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (dead hc.2.1).elim
  · exact (dead hc.2.2.1).elim
  · exact (dead hc.2.2.1).elim
  · -- The back's state is `2`.
    have e1 := ne_val (env := E) (w := .W32) (a := .un (.zext .W8) .W32 (.reg .rax)) (b := .lit 2) (x := 2) (y := 2)
      (by rw [zext_mod vax]; decide) (by rw [lit_toNat (by decide)]; decide)
    exact absurd rfl (of_decide_eq_true (e1.symm.trans hc.1))
  · -- An empty path is not longer than nothing.
    have e1 := above_val (env := E) (w := .W64) (w64 v12) (w64 v12)
    exact absurd (of_decide_eq_true (e1.symm.trans hc.1)) (Nat.lt_irrefl len)
  · have e1 := eq_val (env := E) (w := .W64) (b := .lit 0) (w64 (and_self_toNat v12)) (w64 (lit_toNat (by decide)))
    have h3 := of_decide_eq_true (e1.symm.trans hc.2.1)
    refine start hp hP hS' hpc1
      (keep h hE hm h2 rfl rfl rfl rfl rfl ((hE.keepR hm rfl).trans h.r8) rfl (by decide)) ?_ (by omega) (by omega)
    rw [show reg st1.data .rax = _ from hm.regs .rax _ rfl]
    exact merge_mod (lit8 (by decide) (by decide))
  · -- Two bytes or more.
    have e1 := eq_val (env := E) (w := .W64) (b := .lit 0) (w64 (and_self_toNat v12)) (w64 (lit_toNat (by decide)))
    have e2 := ne_val (env := E) (w := .W64) (b := .lit 1) (w64 v12) (w64 (lit_toNat (by decide)))
    have h3 := of_decide_eq_true (e2.symm.trans hc.1)
    have h4 := of_decide_eq_false (e1.symm.trans hc.2.1)
    have hL := keep h hE hm h2 rfl rfl rfl rfl rfl ((hE.keepR hm rfl).trans h.r8) rfl (by decide)
    clear hm hc hE e0 e1 e2 dead v12 vax
    refine hL.toBs.walk hp hP hS' [(p, 2)] (path_reg hP Nat.two_pos (by omega)) [(.r8, .ptr 3 0)] w129 150 (by decide)
      ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl hpc1 (fun E hE ↦ ⟨hL.r8.trans (hE.ptr0 (r := 3) rfl).symm, trivial⟩)
      fun lf hlf E st2 hE ⟨hm, hc, hpc2⟩ h5 ↦ ?_
    have v12 : ((Sym.reg .r12).eval E).toNat = len := hE.regN hL.r12
    have b0 := hL.i.pathByte F' hP.path (path_out hP) hE (r := 3) (i := 0) (o := 0) (sz := 2) (by rw [hp0]; rfl)
      (by omega)
    have b1 := hL.i.pathByte F' hP.path (path_out hP) hE (r := 3) (i := 0) (o := 1) (sz := 2) (by rw [hp0]; rfl)
      (by omega)
    have g0 := ne_val (env := E) (w := .W8) (b := .lit 46) (w8 b0 (bt_lt _ _)) (w8 (lit_toNat (by decide)) (by decide))
    have g1 := ne_val (env := E) (w := .W8) (b := .lit 47) (w8 b1 (bt_lt _ _)) (w8 (lit_toNat (by decide)) (by decide))
    have a0 := above_val (env := E) (w := .W64) (b := .lit 0) (w64 v12) (w64 (lit_toNat (by decide)))
    have a1 := above_val (env := E) (w := .W64) (b := .lit 1) (w64 v12) (w64 (lit_toNat (by decide)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl | rfl | rfl
    · have h6 := of_decide_eq_true (g0.symm.trans hc.2.1)
      refine call0 hp hC hP hS ih hpc2 (Cl.of hE hL hm h5 (v := .ptr 3 0) (hE.ptr0 (r := 3) rfl) rfl rfl rfl rfl rfl rfl
        rfl rfl (by decide) (by decide)) ?_
      rw [lbe_dot (by decide), ite_eq_right fun h7 ↦ h6 h7.2.1]
      omega
    · have h6 := of_decide_eq_false (a0.symm.trans hc.1)
      omega
    · have h6 := of_decide_eq_true (g1.symm.trans hc.2.1)
      refine call0 hp hC hP hS ih hpc2 (Cl.of hE hL hm h5 (v := .ptr 3 0) (hE.ptr0 (r := 3) rfl) rfl rfl rfl rfl rfl rfl
        rfl rfl (by decide) (by decide)) ?_
      rw [lbe_dot (by decide)]
      split <;> omega
    · have h6 := of_decide_eq_false (a0.symm.trans hc.1)
      omega
    · refine call0 hp hC hP hS ih hpc2 (Cl.of hE hL hm h5 (v := .ptr 3 0) (hE.ptr0 (r := 3) rfl) rfl rfl rfl rfl rfl rfl
        rfl rfl (by decide) (by decide)) ?_
      rw [lbe_dot (by decide)]
      split <;> omega
    · have h6 := of_decide_eq_false (a1.symm.trans hc.1)
      omega
  · -- One byte.
    have e2 := ne_val (env := E) (w := .W64) (b := .lit 1) (w64 v12) (w64 (lit_toNat (by decide)))
    have h3 := Classical.not_not.mp (of_decide_eq_false (e2.symm.trans hc.1))
    have hL := keep h hE hm h2 rfl rfl rfl rfl rfl ((hE.keepR hm rfl).trans h.r8) rfl (by decide)
    clear hm hc hE e0 e2 dead v12 vax
    refine hL.toBs.walk hp hP hS' [(p, 1)] (path_reg hP Nat.one_pos (by omega)) [(.r8, .ptr 3 0)] w125 150 (by decide)
      ⟨rfl, rfl, rfl, rfl, trivial⟩ rfl hpc1 (fun E hE ↦ ⟨hL.r8.trans (hE.ptr0 (r := 3) rfl).symm, trivial⟩)
      fun lf hlf E st2 hE ⟨hm, hc, hpc2⟩ h5 ↦ ?_
    have v12 : ((Sym.reg .r12).eval E).toNat = len := hE.regN hL.r12
    have b0 := hL.i.pathByte F' hP.path (path_out hP) hE (r := 3) (i := 0) (o := 0) (sz := 1) (by rw [hp0]; rfl)
      (by omega)
    have g0 := eq_val (env := E) (w := .W8) (b := .lit 46) (w8 b0 (bt_lt _ _)) (w8 (lit_toNat (by decide)) (by decide))
    have a0 := above_val (env := E) (w := .W64) (b := .lit 0) (w64 v12) (w64 (lit_toNat (by decide)))
    have a1 := above_val (env := E) (w := .W64) (b := .lit 1) (w64 v12) (w64 (lit_toNat (by decide)))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl
    · have h6 := of_decide_eq_true (a1.symm.trans hc.1)
      omega
    · -- `.` alone is left.
      have h6 := of_decide_eq_true (g0.symm.trans hc.2.1)
      refine start hp hP hS' hpc2
        (keep hL hE hm h5 rfl rfl rfl rfl rfl (hE.ptrR hm (r := 3) rfl rfl) rfl (by decide)) ?_ (by omega) fun _ ↦ h6
      rw [show reg st2.data .rax = _ from hm.regs .rax _ rfl]
      exact lit8 (by decide) (by decide)
    · have h6 := of_decide_eq_false (g0.symm.trans hc.2.1)
      refine call0 hp hC hP hS ih hpc2 (Cl.of hE hL hm h5 (v := .ptr 3 0) (hE.ptr0 (r := 3) rfl) rfl rfl rfl rfl rfl rfl
        rfl rfl (by decide) (by decide)) ?_
      rw [lbe_dot (by decide), ite_eq_right fun h7 ↦ h6 h7.2.1]
      omega
    · have h6 := of_decide_eq_false (a0.symm.trans hc.1)
      omega

/-! ### The entry -/

/-- What the entry's walk needs, for either root byte. -/
theorem entry (hp : NativeRustcX64.Placed code k) (hP : NextPre S p n R m0) (hS : 128 ≤ S) {lv : List Leaf} {cuts : List Nat}
    (hw : run code jumpTargets cuts 0 (cutS [136, 56, 59] [] [(.rsp, .ptr 0 128), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)] []
      [⟨2, 56, 1, .lit 1⟩, ⟨2, 57, 1, .lit 2⟩, ⟨2, 58, 1, .lit R⟩]) = some lv)
    (hchk : lv.all (leafOk 0 [(0, 0, 128)] kp) = true) {Q : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ E st', EnvOf E m0 (regsOf 128 m0 (outs m0) []) → lf.Holds E k st' →
      In S 128 (NextG m0) [] kp m0 st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q ⟨m0, Host.addrOf (k + 0)⟩ := by
  refine (In.start (kp := kp) (fn0 hP hS) hP.df).walk hp (fn0 hP hS) (st := ⟨m0, Host.addrOf (k + 0)⟩) (outs m0) []
    (fun r hr ↦ ?_)
    (.cons (fun r hr ↦ ?_) (List.pairwise_singleton _ _)) (fun _ _ _ hr ↦ nomatch hr) hw 0 [] hchk
    ⟨rfl, rfl, rfl, trivial⟩ rfl rfl
    (fun E hE ↦ ⟨?_, (hE.ptr0 (r := 1) rfl).symm, (hE.ptr0 (r := 2) rfl).symm, trivial⟩) (fun _ _ ↦ trivial)
    (fun E hE w hw i hi ↦ ?_) (fun _ _ _ hq ↦ absurd hq inLim_nil)
    fun lf hlf E st' hE hh h1 _ ↦ cont lf hlf E st' hE hh h1
  · simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨hP.out, Nat.succ_pos _⟩
    · exact ⟨hP.self, Nat.succ_pos _⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact hP.sep
  · exact fr_top.symm.trans (hE.ptr (r := 0) (o := 128) rfl rfl).symm
  · have known : ∀ (o c : Nat), c < 256 → WordAt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 o) 1 c → ∀ i < 1,
        E.mem0.get? (E.base 2 + BitVec.ofNat 64 (o + i)) = some (byteOf
          ((Sym.lit c).eval E) i) := fun o c hc h i hi ↦ by
      rw [hE.base (r := 2) rfl, hE.mem]
      rw [← lit_toNat (env := E) (Nat.lt_trans hc (by decide))] at h
      exact h.bytes i hi
    have hR : R < 256 := Nat.lt_of_le_of_lt hP.root (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact known 56 1 (by decide) hP.comps.front i hi
    · exact known 57 2 (by decide) hP.back i hi
    · exact known 58 R hR hP.comps.root i hi

/-- `self` at the entry's leaf. -/
theorem entry_cp (hP : NextPre S p n R m0) {E : Env} {st : MachineState} (hE : EnvOf E m0 (regsOf 128 m0 (outs m0) []))
    {L : SState} (hm : Match E L st.data)
    (hw : ((List.range 59).all fun i ↦ i == 57 || findWrite 2 i L.mem == none) = true) : Cp m0 p n R st.data := by
  have h1 := hP.comps.ptr
  rw [← show reg m0 .rsi + BitVec.ofNat 64 0 = reg m0 .rsi from BitVec.add_zero _] at h1
  exact Cp.leaf ⟨h1, hP.comps.len, hP.comps.front, hP.comps.root⟩ hE hm hw

/-- **A run on a path without a root.** -/
theorem run0 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hP : NextPre S p n 0 m0) (hS : 128 + S0 ≤ S) :
    Eventually (step1 Host.exe) (Goal S p n 0 m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 128 ≤ S := Nat.le_trans (Nat.le_add_right 128 S0) hS
  refine entry hp hP hS' wEntry0 (by decide) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact absurd rfl (of_decide_eq_true ((ne_val (env := E) (w := .W8) (b := .lit 0) (no_end _ _)
      (w8 (lit_toNat (by decide)) (by decide))).symm.trans hc.1))
  · have h2 := h1.save (rs := rs) (saves_written hE hm (by decide) (by decide))
    have h0 : reg m0 .rsi + BitVec.ofNat 64 0 = reg m0 .rsi := BitVec.add_zero _
    refine at114 hp hC hP hS n st1 hpc1
      ⟨⟨Bs.leaf hE hm h2 rfl rfl rfl rfl, entry_cp hP hE hm (by decide), Cut.all _⟩, ?_, ?_, ?_⟩ ?_
    · rw [show reg st1.data .r12 = _ from hm.regs .r12 _ rfl]
      exact hE.loadN (r := 2) rfl hP.comps.len (word_lt hP.comps.len)
    · refine (hm.regs .r8 _ rfl).trans ?_
      rw [hE.load (r := 2) rfl (by rw [h0]; exact hP.comps.ptr), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · exact (hm.regs .rdi _ rfl).trans (hE.ptr (r := 0) (o := 16) rfl rfl)
    · rw [show reg st1.data .rax = _ from hm.regs .rax _ rfl]
      exact lit8 (by decide) (by decide)

/-- **A run on a path with a root.** -/
theorem run1 (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hP : NextPre S p n 1 m0) (hS : 128 + S0 ≤ S) :
    Eventually (step1 Host.exe) (Goal S p n 1 m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 128 ≤ S := Nat.le_trans (Nat.le_add_right 128 S0) hS
  refine entry hp hP hS' wEntry1 (by decide) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact absurd rfl (of_decide_eq_true ((ne_val (env := E) (w := .W8) (b := .lit 0) (no_end _ _)
      (w8 (lit_toNat (by decide)) (by decide))).symm.trans hc.1))
  · have h2 := h1.save (rs := rs) (saves_written hE hm (by decide) (by decide))
    refine at40 hp hC hP hS n st1 hpc1
      ⟨⟨Bs.leaf hE hm h2 rfl rfl rfl rfl, entry_cp hP hE hm (by decide), Cut.all _⟩, ?_, ?_, ?_, (hP.slash rfl).1⟩
    · rw [show reg st1.data .r15 = _ from hm.regs .r15 _ rfl]
      exact hE.loadN (r := 2) rfl hP.comps.len (word_lt hP.comps.len)
    · exact (hm.regs .r12 _ rfl).trans (hE.ptr (r := 0) (o := 16) rfl rfl)
    · rw [show reg st1.data .r13 = _ from hm.regs .r13 _ rfl]
      exact rootBit _ (Nat.le_refl 1) (Nat.le_refl 1)

end

/-- **`Components::next_back` meets its contract.** -/
theorem next_spec [Host] {k S S0 : Nat} (hp : NativeRustcX64.Placed code k) (hC : ParseSpec S0) (hS : 128 + S0 ≤ S) :
    NextBackSpec S := by
  intro p n R m0 hP
  rw [show Kraken.label! nextBackLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have h1 : R = 0 ∨ R = 1 := by
    have := hP.root
    omega
  rcases h1 with rfl | rfl
  · exact run0 hp hC hP hS
  · exact run1 hp hC hP hS

end

end ProverAsm.Runtime.Topo.PathBack.Next
