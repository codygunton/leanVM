module

public import ProverAsm.Bus.X64.Table.Jobs.Sums
public import ProverAsm.Bus.X64.Table.Jobs.FoldVec
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageClosure0Closure1
public meta import ProverAsm.Bus.X64.Table.Jobs.Sums
import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::fold_and_message`: one block folded

The loop from `.LBB358_50` folds a block's vectors: first those of the lower half, whose pointer R12 is, then, with R12 zero, those of the upper half.
`foldA_step` and `foldB_step` are one vector of each, and `fold_block` is the loop.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- The control code: only the frame is a region. -/
def cp : Ph where
  sizes := [2088]
  ro := []
  regs := [(.rsp, .ptr 0 8)]
  lim := []

def cuts : List Nat := [14, 35, 89, 95, 400, 835, 860, 1030, 1047, 1060, 1115, 1121, 1329, 1339, 1345, 1351, 1355, 1360, 1364]

/-- **Nothing but registers changed**, of the vector ones none of `vl`. -/
structure Quiet (vl : List RegMm) (d d' : MachineData) : Prop where
  mem : d'.dmem = d.dmem
  vec : ∀ r ∈ vl, ∀ j < 8, lane64 (d'.zmms.get512 r) j = lane64 (d.zmms.get512 r) j
  df : d'.df = d.df

/-- A vector folded by the challenge, lane by lane. -/
def foldE (a a' r : Nat → F192) (l : Nat) : F192 := (a l).add (mul ((a l).add (a' l)) (r l))

end

sym_walk w1030 := run code (jumpTable code) cuts 1030 (cp.S [])

public section

/-- A part of an object. -/
theorem _root_.ProverX64V3Clmul.Whir.Slots.WObj.part {x : Cx} {a : BitVec 64} {n : Nat} (h : WObj x a n) {o m : Nat} (hm : 0 < m) (hle : o + m ≤ n) : WObj x (off a o) m := by
  refine ⟨?_, hm, fun i hi ↦ ?_⟩
  · have := h.1
    unfold NoWrap at this ⊢
    rw [ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off h.1 (by omega)]
    omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.2.2 _ (by omega)

theorem _root_.ProverX64V3Clmul.Whir.Slots.Obj.part {x : Cx} {a : BitVec 64} {n : Nat} (h : Obj x a n) {o m : Nat} (hm : 0 < m) (hle : o + m ≤ n) : Obj x (off a o) m := by
  refine ⟨?_, hm, fun i hi ↦ ?_⟩
  · have := h.1
    unfold NoWrap at this ⊢
    rw [ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off h.1 (by omega)]
    omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.2.2 _ (by omega)

theorem _root_.ProverAsm.Bus.X64.Table.VecW.of_agree {d d' : DataMem} {a : BitVec 64} {f : Nat → F192} (h : VecW d a f) (hd : ∀ i < 192, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    VecW d' a f := fun l hl c hc ↦ (h l hl c hc).of_agree fun t ht ↦ hd _ (by have := vecO_le hl hc; omega)

/-- The frame is off the code's own bytes, and off what it reads. -/
theorem frR_scr {x : Cx} (h : Good x) {lo hi : Nat} (hh : hi ≤ x.fsz + 8) {a : BitVec 64} (ha : FrR x lo hi a) : scratchRet x.m0 x.S a := by
  have h1 := h.rsp; have h2 := h.room
  unfold FrR at ha
  rw [h.scrR]
  omega

variable {x : Cx} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} {st st' : MachineState}

/-- A stretch leaves what the code only reads. -/
theorem _root_.ProverX64V3Clmul.Whir.Slots.Did.read (hD : Did x pc ch L W st st') (h : Good x) (hL : ∀ q ∈ L, q.2 ≤ x.fsz + 8) (hW : ∀ a, W a → x.O a) {a : BitVec 64} (ha : x.R a) :
    st'.data.dmem.get? a = st.data.dmem.get? a := hD.same a fun hn ↦ by
  rcases hn with hn | ⟨q, hq, hn⟩
  · exact (h.reads a ha).2.2 (hW a hn)
  · exact (h.reads a ha).2.1 (frR_scr h (hL q hq) hn)

/-- It leaves the code's own bytes that it does not write. -/
theorem _root_.ProverX64V3Clmul.Whir.Slots.Did.own (hD : Did x pc ch L W st st') (h : Good x) (hL : ∀ q ∈ L, q.2 ≤ x.fsz + 8) {a : BitVec 64} (ha : x.O a) (hW : ¬ W a) :
    st'.data.dmem.get? a = st.data.dmem.get? a := hD.same a fun hn ↦ by
  rcases hn with hn | ⟨q, hq, hn⟩
  · exact hW hn
  · exact (h.owns a ha).2 (frR_scr h (hL q hq) hn)

/-- Two stretches in turn. -/
theorem _root_.ProverX64V3Clmul.Whir.Slots.Did.trans {pc' : Int64} {ch' : List Reg64} {W' : BitVec 64 → Prop} {st'' : MachineState} (h1 : Did x pc ch L W st st') (h2 : Did x pc' ch' L W' st' st'')
    {W'' : BitVec 64 → Prop} (hW : ∀ a, W a ∨ W' a → W'' a) : Did x pc' (ch ++ ch') L W'' st st'' where
  pc := h2.pc
  regs r hr := (h2.regs r fun hn ↦ hr (List.mem_append_right _ hn)).trans (h1.regs r fun hn ↦ hr (List.mem_append_left _ hn))
  df := h2.df.trans h1.df
  kept := h1.kept.trans h2.kept
  same a ha := (h2.same a fun hn ↦ ha (hn.imp_left fun hn ↦ hW a (.inr hn))).trans (h1.same a fun hn ↦ ha (hn.imp_left fun hn ↦ hW a (.inl hn)))

/-- The same with fewer claims. -/
theorem _root_.ProverX64V3Clmul.Whir.Slots.Did.mono (h : Did x pc ch L W st st') {ch' : List Reg64} {L' : List (Nat × Nat)} {W' : BitVec 64 → Prop} (hc : ∀ r ∈ ch, r ∈ ch')
    (hL : ∀ q ∈ L, ∃ q' ∈ L', q'.1 ≤ q.1 ∧ q.2 ≤ q'.2) (hW : ∀ a, W a → W' a) : Did x pc ch' L' W' st st' where
  pc := h.pc
  regs r hr := h.regs r fun hn ↦ hr (hc r hn)
  df := h.df
  kept := h.kept
  same := h.same.mono fun a ha ↦ ha.imp (hW a) fun ⟨q, hq, h1, h2⟩ ↦ by
    obtain ⟨q', hq', h3, h4⟩ := hL q hq
    exact ⟨q', hq', by omega, by omega⟩

variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- The control code's start. -/
theorem AtF.ctl {i : Nat} (h : AtF x k i st) {vl : List RegMm} (hi : Hi st.data vl) :
    Rgs x cp [(rspOf x.m0 - 2080#64, 2088)] ∧ PSt cp [(rspOf x.m0 - 2080#64, 2088)] k i st.data vl (fun _ ↦ 0) [] st := by
  have hr : Rgs x cp [(rspOf x.m0 - 2080#64, 2088)] := by
    refine ⟨by rw [h.fsz]; rfl, by decide, fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' _ _ ↦ ?_⟩
    · cases hro
    all_goals
      have := (List.getElem?_eq_some_iff.1 hb).1
      simp only [List.length_singleton] at this
      omega
  refine ⟨hr, hr.start h.good h.kept h.pc ⟨rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) hi
    (fun _ hm ↦ by cases hm)⟩
  simp only [cp, List.mem_singleton, forall_eq]
  exact h.rsp.trans (rsp_ptr x)

omit [Host] in
theorem vreg_own (p : Ph) {vl : List RegMm} {r : RegMm} (h : r ∈ vl) : (p.S vl).vreg r = some (own4 r) := by
  show vlookup r (vl.map fun r ↦ (r, own4 r)) = _
  induction vl with
  | nil => cases h
  | cons q vl ih =>
    rw [List.map_cons, vlookup]
    split
    · rename_i hq; rw [hq]
    · rename_i hq
      exact ih ((List.mem_cons.1 h).resolve_left fun e ↦ hq e.symm)

/-- A control leaf without writes. -/
theorem _root_.ProverX64V3Clmul.Whir.Slots.PSt.quiet {p : Ph} {bs : List (BitVec 64 × Nat)} {i : Nat} {m0 : MachineData} {vl : List RegMm} {b : Nat → BitVec 64} {tab : Tab} (h : PSt p bs k i m0 vl b tab st)
    {S : SState} {d : MachineData} (hm : Match (p.env bs st.data) S d) (hw : S.mem = []) (hv : ∀ r ∈ vl, S.vreg r = some (own4 r)) : Quiet vl st.data d where
  mem := Std.ExtHashMap.ext_getElem? fun a ↦ hm.sameOutside_within h.wf (lim := []) (by unfold writesWithin; rw [hw]; rfl) a fun ⟨_, hq, _⟩ ↦ by cases hq
  vec r hr j hj := by
    rw [hm.vregs r _ (hv r hr) j (by simp only [AvxWidth.bits]; omega), h.m.vregs r _ (vreg_own p hr) j (by simp only [AvxWidth.bits]; omega)]
  df := hm.df

omit [Host] in
/-- A control leaf without writes, as a stretch. -/
theorem Quiet.did {vl : List RegMm} (h : Quiet vl st.data st'.data) (hpc : st'.pc = pc) (hr : ∀ r, r ∉ ch → st'.data.regs.get64 r = st.data.regs.get64 r) : Did x pc ch L W st st' where
  pc := hpc
  regs := hr
  df := h.df
  kept a ha := by rw [h.mem]; exact ha
  same a _ := by rw [h.mem]

/-- A stretch's end as the next one's start. -/
theorem AtF.next {i j : Nat} (h : AtF x k i st) (hD : Did x (Host.addrOf (k + j)) ch L W st st') (hr : Reg64.rsp ∉ ch) : AtF x k j st' :=
  ⟨h.good, h.fsz, h.kept.trans hD.kept, hD.pc, (hD.regs _ hr).trans h.rsp⟩

omit [Host] in
/-- `192 c`, as the code computes it. -/
theorem eval192 [Kraken.Labels] {env : Env} {s : Sym} {c : Nat} (h : s.eval env = BitVec.ofNat 64 c) :
    (Sym.bin .add .W64 (.bin .shl .W64 s (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 s (.lit 6)) (.lit 2))).eval env = BitVec.ofNat 64 (192 * c) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h, shiftCount_lit .W64 6 (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

omit [Host] in
theorem eval_ult [Kraken.Labels] {env : Env} {s t : Sym} {a b : Nat} (hs : s.eval env = BitVec.ofNat 64 a) (ht : t.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .ult .W64 s t).eval env = decide (a < b) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hs, ht, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

omit [Host] in
theorem eval_test [Kraken.Labels] {env : Env} {s : Sym} : (SBool.cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)).eval env = decide (s.eval env = 0) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rfl

@[expose] def foldL : List (Nat × Nat) := [(56, 216), (456, 680)]
@[expose] def foldCh : List Reg64 := [.rbx, .rbp, .r8, .r11, .r12, .r14]

/-- The registers of the loop: the width, the four chunks' blocks, the challenge. -/
structure FoldRegs (w : Nat) (lo hi lu hu r : BitVec 64) (st : MachineState) : Prop where
  rsi : reg st.data .rsi = BitVec.ofNat 64 w
  rax : reg st.data .rax = hi
  rdi : reg st.data .rdi = lu
  rdx : reg st.data .rdx = hu
  r9 : reg st.data .r9 = r

/-- One vector from the loop's head on, the choice of the two pointers given. -/
theorem fold_one (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (h : AtF x k 860 st) (htb : TblIn x)
    (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {p q r : BitVec 64} (h11 : reg st.data .r11 = p) (hbp : reg st.data .rbp = q) (h9 : reg st.data .r9 = r)
    (ap : p.toNat % 32 = 0) (aq : q.toNat % 32 = 0) (ar : r.toNat % 32 = 0) (oP : WObj x p 192) (oQ : Obj x q 192) (oR : Obj x r 192) {fp fq fr : Nat → F192}
    (vP : VecW st.data.dmem p fp) (vQ : VecW st.data.dmem q fq) (vR : VecW st.data.dmem r fr) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 1030)) [] foldL (InRange p 192) st st' → VecW st'.data.dmem p (foldE fp fq fr) → Eventually tr R st') : Eventually tr R st :=
  fold_vec hlift hp h.good h.fsz htb h.kept hR h.pc h.rsp h11 hbp h9 ap aq ar oP oQ oR vP vQ vR cont

/-- **A vector of the lower half.** -/
theorem foldA_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (h : AtF x k 1030 st) (htb : TblIn x)
    (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {w c : Nat} {lo hi lu hu r : BitVec 64} (hr : FoldRegs w lo hi lu hu r st) (hc : c < w) (hw : 192 * w < 2 ^ 64)
    (h12 : reg st.data .r12 = lo) (hn : lo ≠ 0) (hbx : reg st.data .rbx = BitVec.ofNat 64 c)
    (ap : (off lo (192 * c)).toNat % 32 = 0) (aq : (off lu (192 * c)).toNat % 32 = 0) (ar : r.toNat % 32 = 0) (oP : WObj x (off lo (192 * c)) 192)
    (oQ : Obj x (off lu (192 * c)) 192) (oR : Obj x r 192) {fp fq fr : Nat → F192}
    (vP : VecW st.data.dmem (off lo (192 * c)) fp) (vQ : VecW st.data.dmem (off lu (192 * c)) fq) (vR : VecW st.data.dmem r fr) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 1030)) foldCh foldL (InRange (off lo (192 * c)) 192) st st' → VecW st'.data.dmem (off lo (192 * c)) (foldE fp fq fr) →
      reg st'.data .r12 = lo → reg st'.data .rbx = BitVec.ofNat 64 (c + 1) → reg st'.data .r8 = reg st.data .r8 → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hrg, s0⟩ := h.ctl (vl := []) (fun _ hm ↦ by cases hm)
  have eb : (Sym.reg .rbx).eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) = BitVec.ofNat 64 c := hbx
  have es : (Sym.reg .rsi).eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) = BitVec.ofNat 64 w := hr.rsi
  have c1 := eval_ult eb es (by omega) (by omega)
  have c2 := eval_test (env := cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) (s := .reg .r12)
  have c3 : decide ((Sym.reg .r12).eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) = 0) = false := decide_eq_false (by
    show ¬ reg st.data .r12 = 0
    rw [h12]; exact hn)
  refine s0.segIf hlift hp (hrg.inB h.good) w1030 (S := w1030.S2) (j := 860) ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_ fun s1 hm hpc ↦ ?_
  · refine ⟨fun hcs ↦ ?_, fun hcs ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩, fun hcs ↦ ?_, fun hcs ↦ ?_, trivial⟩
    · exact absurd ((c2.trans c3).symm.trans hcs.2.1) (by decide)
    · exact absurd ((c2.trans c3).symm.trans hcs.2.1) (by decide)
    · exact absurd (c1.symm.trans hcs.2.1) (by simp [hc])
    · exact absurd (c1.symm.trans hcs.2.1) (by simp [hc])
  have hq := s0.quiet hm rfl (fun _ hm ↦ by cases hm)
  have rg : ∀ r, r ∉ foldCh → s1.data.regs.get64 r = st.data.regs.get64 r := fun _ hn ↦ s0.regs_same hm (by decide) hn
  have d1 : Did x (Host.addrOf (k + 860)) foldCh foldL (InRange (off lo (192 * c)) 192) st s1 := hq.did hpc rg
  have h1 := h.next d1 (by simp [foldCh])
  have e192 := eval192 eb
  have r11 : reg s1.data .r11 = off lo (192 * c) := (hm.regs .r11 _ rfl).trans (by
    show BinOp.apply .add .W64 (reg st.data .r12) _ = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [e192, h12])
  have rbp : reg s1.data .rbp = off lu (192 * c) := (hm.regs .rbp _ rfl).trans (by
    show BinOp.apply .add .W64 (reg st.data .rdi) _ = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [e192, hr.rdi])
  refine fold_one hlift hp h1 htb (by rw [hq.mem]; exact hR) r11 rbp ((rg .r9 (by simp [foldCh])).trans hr.r9) ap aq ar oP oQ oR (by rw [hq.mem]; exact vP) (by rw [hq.mem]; exact vQ)
    (by rw [hq.mem]; exact vR) fun s2 d2 v2 ↦ cont s2 ((d1.trans d2 (W'' := InRange (off lo (192 * c)) 192) fun a ha ↦ ha.elim id id).mono (by simp) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h) v2 ?_ ?_ ?_
  · exact (d2.regs _ (by simp)).trans ((hm.regs .r12 _ rfl).trans h12)
  · refine (d2.regs _ (by simp)).trans ((hm.regs .rbx _ rfl).trans ?_)
    show BinOp.apply .add .W64 (reg st.data .rbx) 1#64 = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hbx, BitVec.ofNat_add]
  · exact (d2.regs _ (by simp)).trans (hm.regs .r8 _ rfl)

/-- **A vector of the upper half.** -/
theorem foldB_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (h : AtF x k 1030 st) (htb : TblIn x)
    (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {w c : Nat} {lo hi lu hu r : BitVec 64} (hr : FoldRegs w lo hi lu hu r st) (hc : c < w) (hw : 192 * w < 2 ^ 64)
    (h12 : reg st.data .r12 = 0 ∨ reg st.data .rbx = BitVec.ofNat 64 w) (h8 : reg st.data .r8 = BitVec.ofNat 64 c)
    (ap : (off hi (192 * c)).toNat % 32 = 0) (aq : (off hu (192 * c)).toNat % 32 = 0) (ar : r.toNat % 32 = 0) (oP : WObj x (off hi (192 * c)) 192)
    (oQ : Obj x (off hu (192 * c)) 192) (oR : Obj x r 192) {fp fq fr : Nat → F192}
    (vP : VecW st.data.dmem (off hi (192 * c)) fp) (vQ : VecW st.data.dmem (off hu (192 * c)) fq) (vR : VecW st.data.dmem r fr) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 1030)) foldCh foldL (InRange (off hi (192 * c)) 192) st st' → VecW st'.data.dmem (off hi (192 * c)) (foldE fp fq fr) →
      reg st'.data .r12 = 0 → reg st'.data .r8 = BitVec.ofNat 64 (c + 1) → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hrg, s0⟩ := h.ctl (vl := []) (fun _ hm ↦ by cases hm)
  have eb : (Sym.reg .r8).eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) = BitVec.ofNat 64 c := h8
  have es : (Sym.reg .rsi).eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) = BitVec.ofNat 64 w := hr.rsi
  have c1 := eval_ult eb es (by omega) (by omega)
  have c2 := eval_test (env := cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) (s := .reg .r12)
  have c1' : (SBool.not (.cmp .ult .W64 (.reg .r8) (.reg .rsi))).eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) = false := by
    simp only [SBool.eval] at c1 ⊢
    rw [c1]
    simp [hc]
  have c4 : reg st.data .rbx = BitVec.ofNat 64 w → (SBool.cmp .ult .W64 (.reg .rbx) (.reg .rsi)).eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) = false := fun h ↦ by
    rw [eval_ult (env := cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) (s := .reg .rbx) (t := .reg .rsi) (a := w) (b := w) h hr.rsi (by omega) (by omega)]
    simp
  refine s0.segIf hlift hp (hrg.inB h.good) w1030 (S := w1030.S1) (j := 860) ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_ fun s1 hm hpc ↦ ?_
  · refine ⟨fun hcs ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩, fun hcs ↦ ?_, fun hcs ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩, trivial⟩
    · exact absurd (c1'.symm.trans hcs.1) (by decide)
    · rcases h12 with h0 | h0
      · exact absurd ((c2.trans (decide_eq_true h0)).symm.trans hcs.2.1) (by decide)
      · exact absurd ((c4 h0).symm.trans hcs.1) (by decide)
    · exact absurd (c1'.symm.trans hcs.1) (by decide)
  have hq := s0.quiet hm rfl (fun _ hm ↦ by cases hm)
  have rg : ∀ r, r ∉ foldCh → s1.data.regs.get64 r = st.data.regs.get64 r := fun _ hn ↦ s0.regs_same hm (by decide) hn
  have d1 : Did x (Host.addrOf (k + 860)) foldCh foldL (InRange (off hi (192 * c)) 192) st s1 := hq.did hpc rg
  have h1 := h.next d1 (by simp [foldCh])
  have e192 := eval192 eb
  have r11 : reg s1.data .r11 = off hi (192 * c) := (hm.regs .r11 _ rfl).trans (by
    show BinOp.apply .add .W64 (reg st.data .rax) _ = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [e192, hr.rax])
  have rbp : reg s1.data .rbp = off hu (192 * c) := (hm.regs .rbp _ rfl).trans (by
    show BinOp.apply .add .W64 (reg st.data .rdx) _ = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [e192, hr.rdx])
  refine fold_one hlift hp h1 htb (by rw [hq.mem]; exact hR) r11 rbp ((rg .r9 (by simp [foldCh])).trans hr.r9) ap aq ar oP oQ oR (by rw [hq.mem]; exact vP) (by rw [hq.mem]; exact vQ)
    (by rw [hq.mem]; exact vR) fun s2 d2 v2 ↦ cont s2 ((d1.trans d2 (W'' := InRange (off hi (192 * c)) 192) fun a ha ↦ ha.elim id id).mono (by simp) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h) v2 ?_ ?_
  · exact (d2.regs _ (by simp)).trans (hm.regs .r12 _ rfl)
  · refine (d2.regs _ (by simp)).trans ((hm.regs .r8 _ rfl).trans ?_)
    show BinOp.apply .add .W64 (reg st.data .r8) 1#64 = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h8, BitVec.ofNat_add]

/-- **The loop's end.** -/
theorem fold_end (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (h : AtF x k 1030 st) {w : Nat} {lo hi lu hu r : BitVec 64}
    (hr : FoldRegs w lo hi lu hu r st) (hw : 192 * w < 2 ^ 64) (h12 : reg st.data .r12 = 0 ∨ reg st.data .rbx = BitVec.ofNat 64 w) (h8 : reg st.data .r8 = BitVec.ofNat 64 w)
    {R : MachineState → Prop} (cont : ∀ st', Did x (Host.addrOf (k + 1047)) [] [] (fun _ ↦ False) st st' → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨hrg, s0⟩ := h.ctl (vl := []) (fun _ hm ↦ by cases hm)
  have c1' : (SBool.not (.cmp .ult .W64 (.reg .r8) (.reg .rsi))).eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) = true := by
    have := eval_ult (env := cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) (s := .reg .r8) (t := .reg .rsi) h8 hr.rsi (by omega) (by omega)
    simp only [SBool.eval] at this ⊢
    rw [this]
    simp
  have c2 := eval_test (env := cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) (s := .reg .r12)
  have c4 : reg st.data .rbx = BitVec.ofNat 64 w → (SBool.cmp .ult .W64 (.reg .rbx) (.reg .rsi)).eval (cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) = false := fun h ↦ by
    rw [eval_ult (env := cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data) (s := .reg .rbx) (t := .reg .rsi) (a := w) (b := w) h hr.rsi (by omega) (by omega)]
    simp
  refine s0.segIf hlift hp (hrg.inB h.good) w1030 (S := w1030.S0) (j := 1047) ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_ fun s1 hm hpc ↦ ?_
  · refine ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hcs ↦ ?_, fun hcs ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩, fun hcs ↦ ?_, trivial⟩
    · exact absurd (c1'.symm.trans hcs.1) (by decide)
    · rcases h12 with h0 | h0
      · exact absurd ((c2.trans (decide_eq_true h0)).symm.trans hcs.2.1) (by decide)
      · exact absurd ((c4 h0).symm.trans hcs.1) (by decide)
    · exact absurd (c1'.symm.trans hcs.1) (by decide)
  refine cont s1 ((s0.quiet hm rfl (fun _ hm ↦ by cases hm)).did hpc fun _ hn ↦ s0.regs_same hm (by decide) hn)

/-! ## The loop -/

/-- The `w` vectors from `a` on. -/
@[expose] def Vs (d : DataMem) (a : BitVec 64) (w : Nat) (f : Nat → Nat → F192) : Prop := ∀ c < w, VecW d (off a (192 * c)) (f c)

omit [Host] in
theorem off_al {a : BitVec 64} {w c : Nat} (h : NoWrap a (192 * w)) (hc : c < w) (ha : a.toNat % 32 = 0) : (off a (192 * c)).toNat % 32 = 0 := by
  rw [ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off h (by omega)]
  omega

omit [Host] in
/-- Vector `c` is not among the bytes of another one. -/
theorem vec_apart {a : BitVec 64} {w c c' i : Nat} (h : NoWrap a (192 * w)) (hc : c < w) (hc' : c' < w) (hne : c ≠ c') (hi : i < 192) :
    ¬ InRange (off a (192 * c)) 192 (off a (192 * c') + BitVec.ofNat 64 i) := by
  have e1 := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off h (i := 192 * c) (by omega)
  have e2 := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off h (i := 192 * c' + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at e2
  have h1 : (off a (192 * c)).toNat = a.toNat + 192 * c := e1
  have h2 : (off a (192 * c') + BitVec.ofNat 64 i).toNat = a.toNat + (192 * c' + i) := e2
  unfold NoWrap at h
  unfold InRange
  intro hn
  rw [BitVec.toNat_sub, h1, h2] at hn
  omega

omit [Host] in
theorem in_part {a q : BitVec 64} {w c : Nat} (h : NoWrap a (192 * w)) (hc : c < w) (hq : InRange (off a (192 * c)) 192 q) : InRange a (192 * w) q := by
  have h1 : (off a (192 * c)).toNat = a.toNat + 192 * c := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off h (by omega)
  unfold NoWrap at h
  unfold InRange at hq ⊢
  rw [BitVec.toNat_sub] at hq ⊢
  rw [h1] at hq
  have := q.isLt
  omega

/-- A block's memory and what it holds. -/
structure FoldMem (x : Cx) (w : Nat) (lo hi lu hu r : BitVec 64) : Prop where
  wLt : 192 * w < 2 ^ 64
  some : lo ≠ 0
  oLo : ∀ c < w, WObj x (off lo (192 * c)) 192
  oHi : ∀ c < w, WObj x (off hi (192 * c)) 192
  oLu : ∀ c < w, Obj x (off lu (192 * c)) 192
  oHu : ∀ c < w, Obj x (off hu (192 * c)) 192
  nLo : NoWrap lo (192 * w)
  nHi : NoWrap hi (192 * w)
  nLu : NoWrap lu (192 * w)
  nHu : NoWrap hu (192 * w)
  apart : Apart lo (192 * w) hi (192 * w)
  oR : Obj x r 192
  aLo : lo.toNat % 32 = 0
  aHi : hi.toNat % 32 = 0
  aLu : lu.toNat % 32 = 0
  aHu : hu.toNat % 32 = 0
  aR : r.toNat % 32 = 0

omit [Host] in
theorem apart_not {a b q : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : InRange a n q) (hb : InRange b m q) (nb : NoWrap b m) (na : NoWrap a n) : False := by
  unfold Apart at h
  unfold NoWrap at na nb
  unfold InRange at ha hb
  rw [BitVec.toNat_sub] at ha hb
  have := q.isLt
  omega

omit [Host] in
theorem obj_in {x : Cx} {a q : BitVec 64} {n : Nat} (h : WObj x a n) (hq : InRange a n q) : x.O q := by
  have := h.2.2 _ hq
  rwa [BarFix.at_off] at this

omit [Host] in
/-- After vector `c` of the `w` at `a` is folded, all are as they should be. -/
theorem Vs.step {d d' : DataMem} {a : BitVec 64} {w c : Nat} {f g : Nat → Nat → F192} (h : Vs d a w fun c' ↦ if c' < c then g c' else f c') (hc : c < w)
    (hv : VecW d' (off a (192 * c)) (g c)) (hd : ∀ c' < w, c' ≠ c → ∀ i < 192, d'.get? (off a (192 * c') + BitVec.ofNat 64 i) = d.get? (off a (192 * c') + BitVec.ofNat 64 i)) :
    Vs d' a w fun c' ↦ if c' < c + 1 then g c' else f c' := fun c' hc' ↦ by
  by_cases he : c' = c
  · subst he
    simp only [Nat.lt_succ_self, ite_true]
    exact hv
  · have := (h c' hc').of_agree (hd c' hc' he)
    by_cases hl : c' < c
    · simpa [hl, show c' < c + 1 by omega] using this
    · simpa [hl, show ¬ c' < c + 1 by omega] using this

section
variable {w : Nat} {lo hi lu hu r : BitVec 64} {fa fb ga gb : Nat → Nat → F192} {fr : Nat → F192}

theorem foldA_loop (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (htb : TblIn x) (M : FoldMem x w lo hi lu hu r)
    (vQ : Vs x.m0.dmem lu w ga) (vR : VecW x.m0.dmem r fr) {R : MachineState → Prop} : ∀ n c st, c + n = w → AtF x k 1030 st → FoldRegs w lo hi lu hu r st →
    (∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) → reg st.data .r12 = lo → reg st.data .rbx = BitVec.ofNat 64 c →
    Vs st.data.dmem lo w (fun c' ↦ if c' < c then foldE (fa c') (ga c') fr else fa c') →
    (∀ st', Did x (Host.addrOf (k + 1030)) foldCh foldL (InRange lo (192 * w)) st st' → reg st'.data .rbx = BitVec.ofNat 64 w → reg st'.data .r8 = reg st.data .r8 →
      Vs st'.data.dmem lo w (fun c ↦ foldE (fa c) (ga c) fr) → Eventually tr R st') → Eventually tr R st := by
  intro n
  induction n with
  | zero =>
    intro c st hc h hr hR h12 hb hV cont
    obtain rfl : c = w := by omega
    refine cont st ⟨h.pc, fun _ _ ↦ rfl, rfl, Kept.refl _, SameOutside.refl _ _⟩ hb rfl fun c' hc' ↦ ?_
    simpa [hc'] using hV c' hc'
  | succ n ih =>
    intro c st hc h hr hR h12 hb hV cont
    have hcw : c < w := by omega
    have v0 := hV c hcw
    simp only [Nat.lt_irrefl, ite_false] at v0
    refine foldA_step hlift hp h htb hR hr hcw M.wLt h12 M.some hb (off_al M.nLo hcw M.aLo) (off_al M.nLu hcw M.aLu) M.aR (M.oLo c hcw) (M.oLu c hcw) M.oR v0
      ((vQ c hcw).of_agree fun i hi ↦ hR _ ((M.oLu c hcw).2.2 i hi)) (vR.of_agree fun i hi ↦ hR _ (M.oR.2.2 i hi)) fun s1 d1 v1 e12 eb e8 ↦ ?_
    have hL : ∀ q ∈ foldL, q.2 ≤ x.fsz + 8 := by rw [h.fsz]; decide
    have hW : ∀ a, InRange (off lo (192 * c)) 192 a → x.O a := fun a ha ↦ obj_in (M.oLo c hcw) ha
    refine ih (c + 1) s1 (by omega) (h.next d1 (by simp [foldCh])) ⟨(d1.regs _ (by simp [foldCh])).trans hr.rsi, (d1.regs _ (by simp [foldCh])).trans hr.rax,
      (d1.regs _ (by simp [foldCh])).trans hr.rdi, (d1.regs _ (by simp [foldCh])).trans hr.rdx, (d1.regs _ (by simp [foldCh])).trans hr.r9⟩
      (fun a ha ↦ (d1.read h.good hL hW ha).trans (hR a ha)) e12 eb (hV.step hcw v1 fun c' hc' hne i hi ↦
        d1.own h.good hL ((M.oLo c' hc').2.2 i hi) (vec_apart M.nLo hcw hc' (Ne.symm hne) hi)) fun s2 d2 eb2 e82 v2 ↦ cont s2 ((d1.trans d2 (W'' := InRange lo (192 * w)) fun a ha ↦
        ha.elim (in_part M.nLo hcw) id).mono (fun r hr ↦ (List.mem_append.1 hr).elim id id) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h) eb2 (e82.trans e8) v2

theorem foldB_loop (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (htb : TblIn x) (M : FoldMem x w lo hi lu hu r)
    (vQ : Vs x.m0.dmem hu w gb) (vR : VecW x.m0.dmem r fr) {R : MachineState → Prop} : ∀ n c st, c + n = w → AtF x k 1030 st → FoldRegs w lo hi lu hu r st →
    (∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) → (reg st.data .r12 = 0 ∨ reg st.data .rbx = BitVec.ofNat 64 w) → reg st.data .r8 = BitVec.ofNat 64 c →
    Vs st.data.dmem hi w (fun c' ↦ if c' < c then foldE (fb c') (gb c') fr else fb c') →
    (∀ st', Did x (Host.addrOf (k + 1047)) foldCh foldL (InRange hi (192 * w)) st st' → Vs st'.data.dmem hi w (fun c ↦ foldE (fb c) (gb c) fr) → Eventually tr R st') →
    Eventually tr R st := by
  intro n
  induction n with
  | zero =>
    intro c st hc h hr hR h12 hb hV cont
    obtain rfl : c = w := by omega
    refine fold_end hlift hp h hr M.wLt h12 hb fun s1 d1 ↦ cont s1 (d1.mono (by simp) (by simp) fun _ h ↦ h.elim) fun c' hc' ↦ ?_
    have hL : ∀ q ∈ ([] : List (Nat × Nat)), q.2 ≤ x.fsz + 8 := by simp
    have := (hV c' hc').of_agree fun i hi ↦ d1.own h.good hL ((M.oHi c' hc').2.2 i hi) id
    simpa [hc'] using this
  | succ n ih =>
    intro c st hc h hr hR h12 hb hV cont
    have hcw : c < w := by omega
    have v0 := hV c hcw
    simp only [Nat.lt_irrefl, ite_false] at v0
    refine foldB_step hlift hp h htb hR hr hcw M.wLt h12 hb (off_al M.nHi hcw M.aHi) (off_al M.nHu hcw M.aHu) M.aR (M.oHi c hcw) (M.oHu c hcw) M.oR v0
      ((vQ c hcw).of_agree fun i hi ↦ hR _ ((M.oHu c hcw).2.2 i hi)) (vR.of_agree fun i hi ↦ hR _ (M.oR.2.2 i hi)) fun s1 d1 v1 e12 eb ↦ ?_
    have hL : ∀ q ∈ foldL, q.2 ≤ x.fsz + 8 := by rw [h.fsz]; decide
    have hW : ∀ a, InRange (off hi (192 * c)) 192 a → x.O a := fun a ha ↦ obj_in (M.oHi c hcw) ha
    refine ih (c + 1) s1 (by omega) (h.next d1 (by simp [foldCh])) ⟨(d1.regs _ (by simp [foldCh])).trans hr.rsi, (d1.regs _ (by simp [foldCh])).trans hr.rax,
      (d1.regs _ (by simp [foldCh])).trans hr.rdi, (d1.regs _ (by simp [foldCh])).trans hr.rdx, (d1.regs _ (by simp [foldCh])).trans hr.r9⟩
      (fun a ha ↦ (d1.read h.good hL hW ha).trans (hR a ha)) (.inl e12) eb (hV.step hcw v1 fun c' hc' hne i hi ↦
        d1.own h.good hL ((M.oHi c' hc').2.2 i hi) (vec_apart M.nHi hcw hc' (Ne.symm hne) hi)) fun s2 d2 v2 ↦ cont s2 ((d1.trans d2 (W'' := InRange hi (192 * w)) fun a ha ↦
        ha.elim (in_part M.nHi hcw) id).mono (fun r hr ↦ (List.mem_append.1 hr).elim id id) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h) v2

/-- **One block folded**: its `w` vectors of the lower half at `lo`, with those at `lu`, and its `w` of the upper half at `hi`, with those at `hu`. -/
theorem fold_block (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hp : Placed code k) (htb : TblIn x) (M : FoldMem x w lo hi lu hu r)
    (vQ : Vs x.m0.dmem lu w ga) (vQ' : Vs x.m0.dmem hu w gb) (vR : VecW x.m0.dmem r fr) (h : AtF x k 1030 st) (hr : FoldRegs w lo hi lu hu r st)
    (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) (h12 : reg st.data .r12 = lo) (hb : reg st.data .rbx = 0) (h8 : reg st.data .r8 = 0)
    (vA : Vs st.data.dmem lo w fa) (vB : Vs st.data.dmem hi w fb) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 1047)) foldCh foldL (fun a ↦ InRange lo (192 * w) a ∨ InRange hi (192 * w) a) st st' →
      Vs st'.data.dmem lo w (fun c ↦ foldE (fa c) (ga c) fr) → Vs st'.data.dmem hi w (fun c ↦ foldE (fb c) (gb c) fr) → Eventually tr R st') : Eventually tr R st := by
  have hL : ∀ q ∈ foldL, q.2 ≤ x.fsz + 8 := by rw [h.fsz]; decide
  have own : ∀ {a : BitVec 64}, NoWrap a (192 * w) → (∀ c < w, WObj x (off a (192 * c)) 192) → ∀ q, InRange a (192 * w) q → x.O q := fun {a} hn ho q hq ↦ by
    have hq' : (q - a).toNat < 192 * w := hq
    have := (ho ((q - a).toNat / 192) (by omega)).2.2 ((q - a).toNat % 192) (by omega)
    rw [show off a (192 * ((q - a).toNat / 192)) + BitVec.ofNat 64 ((q - a).toNat % 192) = q by
      show a + _ + _ = q
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]
      exact BarFix.at_off ..] at this
    exact this
  refine foldA_loop hlift hp htb M vQ vR w 0 st (by omega) h hr hR h12 hb (fun c hc ↦ by simpa using vA c hc) fun s1 d1 eb e8 v1 ↦ ?_
  refine foldB_loop hlift hp htb M vQ' vR w 0 s1 (by omega) (h.next d1 (by simp [foldCh])) ⟨(d1.regs _ (by simp [foldCh])).trans hr.rsi, (d1.regs _ (by simp [foldCh])).trans hr.rax,
      (d1.regs _ (by simp [foldCh])).trans hr.rdi, (d1.regs _ (by simp [foldCh])).trans hr.rdx, (d1.regs _ (by simp [foldCh])).trans hr.r9⟩
      (fun a ha ↦ (d1.read h.good hL (own M.nLo M.oLo) ha).trans (hR a ha)) (.inr eb) (e8.trans h8) (fun c hc ↦ ?_) fun s2 d2 v2 ↦
      cont s2 ((d1.trans d2 (W'' := fun a ↦ InRange lo (192 * w) a ∨ InRange hi (192 * w) a) fun _ ha ↦ ha).mono (fun r hr ↦ (List.mem_append.1 hr).elim id id)
        (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h) (fun c hc ↦ ?_) v2
  · simp only [Nat.not_lt_zero, ite_false]
    exact (vB c hc).of_agree fun i hi ↦ d1.own h.good hL ((M.oHi c hc).2.2 i hi) fun hn ↦
      apart_not M.apart hn (in_part M.nHi hc (ProverAsm.Runtime.inRange_ofNat hi (by decide))) M.nHi M.nLo
  · exact (v1 c hc).of_agree fun i hi ↦ d2.own h.good hL ((M.oLo c hc).2.2 i hi) fun hn ↦
      apart_not M.apart (in_part M.nLo hc (ProverAsm.Runtime.inRange_ofNat hi (by decide))) hn M.nHi M.nLo

end

end

end ProverAsm.Bus.X64.Table.Fold
