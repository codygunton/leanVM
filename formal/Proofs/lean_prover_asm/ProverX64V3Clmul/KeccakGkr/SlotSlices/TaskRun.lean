module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Task
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Run
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Task
import ProverAsm.Heavy

/-!
# `slot_slices`' task: from the columns to the vector

`task_ok`: with the environment `v` (`TaskEnv.Ok`), task `t` adds `v.delta t` to its worker's vector (`TaskOk`), or the run stops.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1

sym_walk w169 := run code jt [] 169 (gotS "memset@GOTPCREL")
sym_walk w174 := run code jt [573, 579] 174 s174
sym_walk w186 := run code jt [190] 186 s186
sym_walk w410 := run code jt [414] 410 frS
sym_walk w437 := run code jt [594] 437 (gotS "memcpy@GOTPCREL")
sym_walk w447 := run code jt [454] 447 s447
sym_walk x573 := run code jt [] 573 frS
sym_walk x579 := run code jt [] 579 frS
sym_walk x594 := run code jt [] 594 frS

public section

variable [Host] {k : Nat} {x : Ctx} {bs : List (BitVec 64 × Nat)}

/-- **The columns of the task's window.** -/
theorem task_cols (hx : x.Ok) (hp : Placed code k) {v : TaskEnv} (hv : v.Ok x.cenv x.R x.m0.dmem) {p : BitVec 64} (hb : Blk x p bs) {t : Nat} {a : Nat → UInt8}
    {st : MachineState} (h : AtCols x k v p t a st) :
    Seg x bs (fun st1 ↦ Core x k p a (t + 1) 169 st1 ∧ Ix v t st1 ∧ ColsAt x (v.inp t) 32 st1.data.dmem) st := by
  have hB := hx.fr_nw
  unfold NoWrap at hB
  have hcw := (hv.win h.core.mem (bs := bs) (r := (v.cp, 8 * v.cl)) (by simp [TaskEnv.objs]))
  have hcr := (hv.obj (v.cp, 8 * v.cl) (by simp [TaskEnv.objs])).2.2
  have hle := h.le
  obtain ⟨m1, n1, r1, -⟩ := hv.masks (".LCPI256_7", mask7) (by simp [rodMasks])
  have fx : ∀ {q}, x.R q → st.data.dmem.get? q = x.m0.dmem.get? q ∧ ¬ InRange (x.B + BitVec.ofNat 64 3280) 2048 q := fun hq ↦
    ⟨h.core.mem.fix _ (.inl hq), fun h' ↦ hx.fix_fr (.inl hq) (fr_sub hx (by decide) h')⟩
  have h0 : ColIn x bs (v.cp + BitVec.ofNat 64 (8 * v.base t)) (v.inp t) st := {
    rsp := h.core.rsp
    r13 := h.r13
    win := hcw.sub (by show 8 * v.base t + 2048 ≤ 8 * v.cl; omega) (by decide)
    val := fun i hi ↦ by
      rw [add_off, (fx (hcr _ (by show _ < 8 * v.cl; omega))).1]
      exact hv.cbs _ (by omega)
    off := fun i hi ↦ by rw [add_off]; exact (fx (hcr _ (by show _ < 8 * v.cl; omega))).2
    mask := fun j hj ↦ h.core.mask (120, 4042322160) (by simp [masks]) j hj
    win7 := ⟨fun i hi ↦ by
      have hi : i < 32 := hi
      have := (m1 (i / 8) (by omega)).1 (i % 8) (Nat.mod_lt _ (by decide))
      rw [add_off, show 8 * (i / 8) + i % 8 = i by omega] at this
      rw [(fx (r1 i hi)).1]; exact this, n1, fun i hi ↦ .inl (r1 i hi)⟩
    val7 := fun j hj ↦ (m1 j hj).of_agree fun i hi ↦ by rw [add_off]; exact (fx (r1 _ (by omega))).1
    off7 := fun i hi ↦ (fx (r1 i hi)).2
    fr := frW hx h.core.mem
    wr := frWr hx
    lits := h.lits }
  refine Eventually.monoR (cols_loop hp h0 h.core.pc h.rdx h.rax) fun st1 ⟨p1, s1, c1⟩ ↦ .inr ?_
  have hz : ∀ q, InRange (x.B + BitVec.ofNat 64 3280) 2048 q → BZ x q := fun q hq ↦ LZ.bz hx (by decide) (by decide) (.inl hq)
  exact ⟨s1.ran hx hz, h.core.next hx hb s1 (by decide) hz p1, h.ix.next s1 rfl, c1⟩

/-- The state at the limbs' loop. -/
structure AtFold (x : Ctx) (k : Nat) (v : TaskEnv) (p : BitVec 64) (t : Nat) (a : Nat → UInt8) (st : MachineState) : Prop where
  core : Core x k p a (t + 1) 190 st
  ix : Ix v t st
  cols : ColsAt x (v.inp t) 32 st.data.dmem
  r13 : reg st.data .r13 = v.nib + BitVec.ofNat 64 480
  rax : reg st.data .rax = 0
  mask : Mask14 st.data

/-- The regions of a call of `memset` or `memcpy` through the GOT. -/
theorem got_call (hx : x.Ok) {st : MachineState} (hm : Mem x st.data.dmem) (hrsp : rspOf st.data = x.B + 8#64) {l : Label} (hl : l ∈ runtimeSyms) (hne : l ≠ "__tls_get_addr")
    {l' : Label} (he : gotLabel l = l') {ret : BitVec 64} : Regs x bs st.data.dmem [(gotAddr l, 8)] [1] ∧
      Match (x.env st.data [(gotAddr l, 8)] [1] ret) (gotS l') st.data ∧
      Int64.ofBitVec ((Sym.load 1 0 8).eval (x.env st.data [(gotAddr l, 8)] [1] ret)) = Kraken.label! l := by
  obtain ⟨g1, g2⟩ := hx.gotR hm.fix (bs := bs) hl hne
  refine ⟨.of_ro hm.fr (by simpa using g1) rfl, match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨frame_known hrsp, trivial⟩ ⟨by rw [← he]; rfl, trivial⟩ trivial trivial, ?_⟩
  rw [show (Sym.load 1 0 8).eval _ = (Kraken.label! l).toBitVec from ldW rfl (at0 g2)]
  exact Int64.ofBitVec_toBitVec _

/-- What a callee's writes leave of the columns. -/
theorem cols_keep (hx : x.Ok) {inp : Nat → UInt8} {o n : Nat} (ho : 160 ≤ o) (hn : o + n ≤ 3280) {d d' : DataMem} (h : ColsAt x inp 32 d)
    (hs : ∀ q, ¬ ((∃ i, (i < 8 ∨ 48 ≤ i ∧ i < 56) ∧ q = x.B + BitVec.ofNat 64 i) ∨ LZ x o n q) → d'.get? q = d.get? q) : ColsAt x inp 32 d' := fun g hg q hq ↦ by
  rw [hs _ fun hz ↦ ?_]
  · exact h g hg q hq
  · rcases hz with ⟨i, hi, e⟩ | hz
    · have e1 := (hx.fr_at (i := 3280 + (64 * g + q)) (by omega)).1
      rw [e, (hx.fr_at (i := i) (by omega)).1] at e1
      omega
    · have := LZ.fr hx (by omega) (by omega) hz
      omega

/-- The writes of a walk to a call: the return address, and one word of the frame. -/
@[expose] def HZ (x : Ctx) (q : BitVec 64) : Prop := ∃ i, (i < 8 ∨ 48 ≤ i ∧ i < 56) ∧ q = x.B + BitVec.ofNat 64 i

omit [Host] in
theorem HZ.bz {q : BitVec 64} (h : HZ x q) : BZ x q := let ⟨i, hi, e⟩ := h; .inl ⟨i, by omega, e⟩

theorem Regs.stpH (hx : x.Ok) {st st' : MachineState} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} (h : Regs x bs st.data.dmem rs ro)
    {S : SState} (hm : Match (x.env st.data rs ro ret) S st'.data) {L : List Reg64} (hK : keepsR S L = true)
    (hl : writesWithin S [(0, 0, 8), (0, 48, 56)] = true) : Stp L (HZ x) st st' := by
  refine ⟨fun r hr ↦ hm.regs r _ (keepsR_reg hK hr), hm.df, (hm.sameOutside_within (h.wf hx) hl).mono fun q hq ↦ ?_, hm.kept_ro (h.wf hx)⟩
  obtain ⟨u, hu, b, sz, hg, i, h1, h2, rfl⟩ := lim_at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl <;> cases hg
  · exact ⟨i, .inl h2, rfl⟩
  · exact ⟨i, .inr ⟨h1, h2⟩, rfl⟩

/-- **The buffers cleared, and the `BitFold` checked.** -/
theorem task_zero (hx : x.Ok) (hp : Placed code k) {v : TaskEnv} (hv : v.Ok x.cenv x.R x.m0.dmem) {p : BitVec 64} (hb : Blk x p bs) {t : Nat} {a : Nat → UInt8}
    {st : MachineState} (h : Core x k p a (t + 1) 169 st) (hi : Ix v t st) (hc : ColsAt x (v.inp t) 32 st.data.dmem) : Seg x bs (AtFold x k v p t a) st := by
  have hcs : ∀ r, csL.contains r = false → (Reg64.rsp :: [Reg64.rdx, .rsi, .rdi]).contains r = false ∧ calleeSaved r = true ∨ r = .rsp := by intro r; cases r <;> decide
  obtain ⟨hr, hm, hl⟩ := got_call hx h.mem h.rsp (bs := bs) (l := "memset") (by decide) (by decide) (l' := "memset@GOTPCREL") (by decide) (ret := (Host.addrOf (k + 174)).toBitVec)
  refine hr.walk hx hp w169 h.pc hm ⟨rfl, trivial⟩ ⟨fun s1 ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  refine set_call hx (o := 1744) (n := 1536) (i' := 174) h.mem (hr.stpH hx h1 (L := [.rsp, .rdx, .rsi, .rdi]) (by decide +kernel) (by decide +kernel)) (M := csL) hcs
    (by decide) (by decide) (by decide) h.rsp h.df (h3.1.trans hl) h3.2 ((h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)) (h1.regs .rdi (.ptr 0 1744) (by decide +kernel))
    (h1.regs .rsi (.lit 0) (by decide +kernel)) (h1.regs .rdx (.lit 1536) (by decide +kernel)) fun s2 p2 t2 _ _ ↦ ?_
  have z2 : ∀ q, HZ x q ∨ LZ x 1744 1536 q → BZ x q := fun q hq ↦ hq.elim HZ.bz (LZ.bz hx (by decide) (by decide))
  have c2 := h.next hx hb t2 (by decide) z2 p2
  have i2 := hi.next t2 rfl
  have k2 : ColsAt x (v.inp t) 32 s2.data.dmem := cols_keep hx (o := 1744) (n := 1536) (by decide) (by decide) hc fun q hq ↦ t2.same q hq
  -- The checks of the `BitFold`.
  obtain ⟨g1, g2⟩ := hx.gotR c2.mem.fix (bs := bs) (l := "memset") (by decide) (by decide)
  have hr2 : Regs x bs s2.data.dmem [(x.cenv, 48), (v.fp, 56), (gotAddr "memset", 8)] [1, 2, 3] :=
    .of_ro c2.mem.fr (by simpa using ⟨hv.reg c2.mem hx (r := (x.cenv, 48)) (by simp [TaskEnv.objs]) (Nat.succ_pos _),
      hv.reg c2.mem hx (r := (v.fp, 56)) (by simp [TaskEnv.objs]) (Nat.succ_pos _), g1⟩) rfl
  generalize hE : x.env s2.data [(x.cenv, 48), (v.fp, 56), (gotAddr "memset", 8)] [1, 2, 3] (Host.addrOf (k + 186)).toBitVec = E
  have L1 : (Sym.load 1 32 8).eval E = v.fp := by
    subst hE; exact ldW rfl (hv.word c2.mem (a := x.cenv) (w := v.fp.toNat) (n := 48) (by simp [TaskEnv.ws]) (by simp [TaskEnv.objs]) (by decide))
  have L2 : (Sym.load 2 32 8).eval E = v.nib := by
    subst hE; exact ldW rfl (hv.word c2.mem (a := v.fp) (w := v.nib.toNat) (n := 56) (by simp [TaskEnv.ws]) (by simp [TaskEnv.objs]) (by decide))
  have L5 : (Sym.load 3 0 8).eval E = (Kraken.label! "memset").toBitVec := by subst hE; exact ldW rfl (at0 g2)
  have hm2 : Match E s174 s2.data := by
    have b2 : E.base 2 = v.fp := by subst hE; rfl
    have a1 := L1.trans (b2.symm.trans (ptr0 _).symm)
    subst hE
    have b1 : (x.env s2.data [(x.cenv, 48), (v.fp, 56), (gotAddr "memset", 8)] [1, 2, 3] (Host.addrOf (k + 186)).toBitVec).base 1 = x.cenv := rfl
    have k1 : s2.data.regs.get64 .rbp = (Sym.ptr 1 0).eval (x.env s2.data [(x.cenv, 48), (v.fp, 56), (gotAddr "memset", 8)] [1, 2, 3] (Host.addrOf (k + 186)).toBitVec) := by
      simp only [Sym.eval, b1, ptr0]; exact c2.rbp
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨frame_known c2.rsp, k1, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨a1, trivial⟩
  have pan : ∀ {S : SState} {s : MachineState}, Match E S s.data → keepsR S [.rsp, .rax, .rsi, .rbp, .r13] = true → writesWithin S [(0, 48, 56)] = true →
      S.reg .rsp = some (.ptr 0 8) → Stp [.rax, .rsi, .rbp, .r13] (BZ x) s2 s := fun {S s} h1 hK hW hs ↦ by
    subst hE
    exact (hr2.stp hx h1 hK (lim := [(0, 48, 56)]) hW rfl).fix_rsp ((h1.regs .rsp _ hs).trans c2.rsp.symm)
  have rn2 := t2.ran (bs := bs) hx z2
  refine Eventually.monoR (?_ : Seg x bs (AtFold x k v p t a) s2) fun s hs ↦ hs.imp_right fun hs ↦ ⟨rn2.trans hs.1, hs.2⟩
  refine hr2.walk hx hp w174 (ret := (Host.addrOf (k + 186)).toBitVec) c2.pc (hE ▸ hm2) ⟨trivial, trivial, rfl, trivial⟩ ?_
  rw [hE]
  refine ⟨fun s ⟨h1, _, h3⟩ ↦ c2.panic hx hp (pan h1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl h3 x573 (by simp [stopEntries]),
    fun s ⟨h1, _, h3⟩ ↦ c2.panic hx hp (pan h1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl h3 x579 (by simp [stopEntries]),
    fun s3 ⟨h1, _, h3⟩ ↦ ?_, trivial⟩
  have r13 : reg s3.data .r13 = v.nib := (h1.regs .r13 (.load 2 32 8) (by decide +kernel)).trans L2
  have rsi3 : reg s3.data .rsi = 0 := h1.regs .rsi (.lit 0) (by decide +kernel)
  have rdx3 : reg s3.data .rdx = BitVec.ofNat 64 1536 := h1.regs .rdx (.lit 1536) (by decide +kernel)
  have pc3 := h3.1.trans ((congrArg Int64.ofBitVec L5).trans (Int64.ofBitVec_toBitVec _))
  have rbp3 : reg s3.data .rbp = reg s2.data .rbp := by
    subst hE
    exact ((h1.regs .rbp (.ptr 1 0) (by decide +kernel)).trans (ptr0 _)).trans c2.rbp.symm
  have t3' : Stp [.rsp, .rax, .rdx, .rsi, .rdi, .rbp, .r13] (HZ x) s2 s3 := by subst hE; exact hr2.stpH hx h1 (by decide +kernel) (by decide +kernel)
  have t3 : Stp [.rsp, .rax, .rdx, .rsi, .rdi, .r13] (HZ x) s2 s3 := ⟨fun r hr ↦ by
    by_cases e : r = .rbp
    · rw [e, rbp3]
    · exact t3'.regs r (by revert hr e; cases r <;> decide), t3'.df, t3'.same, t3'.kept⟩
  have rsp3 : rspOf s3.data = x.B := by subst hE; exact (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)
  have rdi3 : reg s3.data .rdi = x.B + BitVec.ofNat 64 160 := by subst hE; exact h1.regs .rdi (.ptr 0 160) (by decide +kernel)
  refine set_call hx (o := 160) (n := 1536) (i' := 186) c2.mem t3 (M := .r13 :: csL) (by intro r; cases r <;> decide) (by decide) (by decide) (by decide) c2.rsp c2.df
    pc3 h3.2 rsp3 rdi3 rsi3 rdx3 fun s4 p4 t4 _ cs4 ↦ ?_
  have z4 : ∀ q, HZ x q ∨ LZ x 160 1536 q → BZ x q := fun q hq ↦ hq.elim HZ.bz (LZ.bz hx (by decide) (by decide))
  have c4 := c2.next hx hb t4 (by decide) z4 p4
  have i4 := i2.next t4 rfl
  have k4 : ColsAt x (v.inp t) 32 s4.data.dmem := cols_keep hx (o := 160) (n := 1536) (by decide) (by decide) k2 fun q hq ↦ t4.same q hq
  -- The nibbles' mask.
  have hr4 : Regs x bs s4.data.dmem [(addrOf ".LCPI256_12", 1)] [1] := .of_ro c4.mem.fr (by
    refine fun r hr ↦ ?_
    cases List.mem_singleton.1 hr
    refine hx.roR c4.mem.fix (by decide) (fun i hi ↦ ?_) (by unfold NoWrap; have := (addrOf ".LCPI256_12").isLt; omega) fun i hi ↦ .inl ?_
    · obtain rfl : i = 0 := by omega
      rw [show addrOf ".LCPI256_12" + BitVec.ofNat 64 0 = addrOf ".LCPI256_12" from BitVec.add_zero _, hv.low4.1]; rfl
    · obtain rfl : i = 0 := by omega
      rw [show addrOf ".LCPI256_12" + BitVec.ofNat 64 0 = addrOf ".LCPI256_12" from BitVec.add_zero _]; exact hv.low4.2) rfl
  have hm4 : Match (x.env s4.data [(addrOf ".LCPI256_12", 1)] [1] 0) s186 s4.data := by
    have m0 : Match (x.env s4.data [(addrOf ".LCPI256_12", 1)] [1] 0) (initRo [1] [5384, 1] [(.rsp, .ptr 0 8)] [(".LCPI256_12", 1)]) s4.data :=
      match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨frame_known c4.rsp, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    refine { m0 with known := fun w hw i hi ↦ ?_ }
    cases List.mem_singleton.1 hw
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    show s4.data.dmem.get? (addrOf ".LCPI256_12" + BitVec.ofNat 64 0) = _
    rw [show addrOf ".LCPI256_12" + BitVec.ofNat 64 0 = addrOf ".LCPI256_12" from BitVec.add_zero _, c4.mem.fix _ (.inl hv.low4.2), hv.low4.1]
    exact congrArg some (by decide : (15 : UInt8) = Sym.byteOf (BitVec.ofNat 64 15) 0)
  refine hr4.walk hx hp w186 (ret := 0) c4.pc hm4 ⟨trivial, trivial⟩ ⟨fun s5 ⟨h5, _, p5⟩ ↦ .done _ (.inr ?_), trivial⟩
  have t5 := (hr4.stp hx h5 (L := [.rsp, .rax, .r13]) (by decide +kernel) (lim := []) (by decide +kernel) rfl).fix_rsp ((h5.regs .rsp (.ptr 0 8) (by decide +kernel)).trans c4.rsp.symm)
  have s5 : ∀ q, s5.data.dmem.get? q = s4.data.dmem.get? q := fun q ↦ hr4.same hx h5 (lim := []) (by decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
  refine ⟨(t4.ran hx z4).trans (t5.ran hx fun _ h ↦ h), c4.next hx hb t5 (by decide) (fun _ h ↦ h) p5, i4.next t5 rfl, fun g hg q hq ↦ ?_, ?_, h5.regs .rax (.lit 0) (by decide +kernel), ?_⟩
  · rw [s5]; exact k4 g hg q hq
  · refine (h5.regs .r13 (.bin .add .W64 (.lit 480) (.reg .r13)) (by decide +kernel)).trans ?_
    show BitVec.ofNat 64 480 + reg s4.data .r13 = _
    rw [cs4 .r13 rfl, r13, BitVec.add_comm]
  · exact VLit.of h5 (r := .mm14) (l := List.replicate 4 0x0f0f0f0f0f0f0f0f) (by decide +kernel)

/-- The state at the call of `memcpy`: the 64 sums in the frame. -/
structure AtSums (x : Ctx) (k : Nat) (v : TaskEnv) (p : BitVec 64) (t : Nat) (a : Nat → UInt8) (st : MachineState) : Prop where
  core : Core x k p a (t + 1) 437 st
  ix : Ix v t st
  r13 : reg st.data .r13 = x.B + BitVec.ofNat 64 1184
  sums : SumsAt v.nibs (v.inp t) (x.B + BitVec.ofNat 64 1744) 1536 st.data.dmem

/-- **The fold of the columns**, to the 64 sums. -/
theorem task_fold (hx : x.Ok) (hp : Placed code k) {v : TaskEnv} (hv : v.Ok x.cenv x.R x.m0.dmem) {p : BitVec 64} (hb : Blk x p bs) {t : Nat} {a : Nat → UInt8}
    {st : MachineState} (h : AtFold x k v p t a st) : Seg x bs (AtSums x k v p t a) st := by
  have hnr := (hv.obj (v.nib, 49152) (by simp [TaskEnv.objs])).2.2
  have fx : ∀ i < 49152, st.data.dmem.get? (v.nib + BitVec.ofNat 64 i) = x.m0.dmem.get? (v.nib + BitVec.ofNat 64 i) ∧
      ¬ InRange (x.B + BitVec.ofNat 64 160) 1536 (v.nib + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨h.core.mem.fix _ (.inl (hnr i hi)), fun h' ↦ hx.fix_fr (.inl (hnr i hi)) (fr_sub hx (by decide) h')⟩
  have h0 : FoldIn x bs v.nib v.nibs (v.inp t) st := {
    rsp := h.core.rsp
    r15 := h.core.r15
    fr := frW hx h.core.mem
    wr := frWr hx
    win := hv.win h.core.mem (by simp [TaskEnv.objs])
    val := fun e he u hu i hi ↦ by rw [(fx _ (by omega)).1]; exact hv.nibsA e he u hu i hi
    off := fun i hi ↦ (fx i hi).2
    cols := h.cols
    mask := h.mask }
  refine eventually_trans _ _ _ _ (fold_limbs hp h0 h.core.pc h.rax h.r13) fun s1 f1 ↦ ?_
  have z1 : ∀ q, InRange (x.B + BitVec.ofNat 64 160) 1536 q → BZ x q := fun q hq ↦ LZ.bz hx (by decide) (by decide) (.inl hq)
  have c1 := h.core.next hx hb f1.stp (by decide) z1 f1.pc
  have i1 := h.ix.next f1.stp rfl
  have hr := c1.toBody.frame (bs := bs)
  refine hr.walk hx hp w410 (ret := 0) c1.pc c1.toBody.frMatch ⟨trivial, trivial⟩ ⟨fun s2 ⟨h2, _, p2⟩ ↦ ?_, trivial⟩
  have t2 := (hr.stp hx h2 (L := [.rsp, .rax, .rcx, .r13]) (by decide +kernel) (lim := []) (by decide +kernel) rfl).fix_rsp ((h2.regs .rsp (.ptr 0 8) (by decide +kernel)).trans c1.rsp.symm)
  have e2 : ∀ q, s2.data.dmem.get? q = s1.data.dmem.get? q := fun q ↦ hr.same hx h2 (lim := []) (by decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
  have c2 := c1.next hx hb t2 (by decide) (fun _ h ↦ h) p2
  have r1 : RowIn x bs v.nibs (v.inp t) s2 := ⟨c2.rsp, frW hx c2.mem, frWr hx, fun o ho ↦ by rw [e2]; exact f1.words o ho⟩
  refine Eventually.monoR (rows_loop hp r1 c2.pc (h2.regs .rax (.ptr 0 1184) (by decide +kernel)) (h2.regs .rcx (.lit 0) (by decide +kernel))) fun s3 f3 ↦ .inr ?_
  have z3 : ∀ q, InRange (x.B + BitVec.ofNat 64 1744) 1536 q → BZ x q := fun q hq ↦ LZ.bz hx (by decide) (by decide) (.inl hq)
  exact ⟨((f1.stp.ran hx z1).trans (t2.ran hx fun _ h ↦ h)).trans (f3.stp.ran hx z3), c2.next hx hb f3.stp (by decide) z3 f3.pc, (i1.next t2 rfl).next f3.stp rfl,
    (f3.stp.regs .r13 rfl).trans (h2.regs .r13 (.ptr 0 1184) (by decide +kernel)), f3.sums⟩

/-- The slot's sums, as the code computes their address. -/
@[expose] def accS : Sym := .bin .add .W64 (.load 0 32 8) (.bin .shl .W64 (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))) (.lit 10))

omit [Host] in
theorem acc_val (r : Nat) : (BitVec.ofNat 64 r + BitVec.ofNat 64 r * BitVec.ofNat 64 2) <<< 10 = BitVec.ofNat 64 (3072 * r) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The state at the products' loop. -/
structure AtMul (x : Ctx) (k : Nat) (v : TaskEnv) (p : BitVec 64) (t : Nat) (a : Nat → UInt8) (st : MachineState) : Prop where
  core : Core x k p a (t + 1) 454 st
  rbx : reg st.data .rbx = BitVec.ofNat 64 (t / v.cnt)
  lt : t % v.cnt < x.slots
  r12 : reg st.data .r12 = p + BitVec.ofNat 64 (3072 * (t % v.cnt))
  rax : reg st.data .rax = v.hv
  rcx : reg st.data .rcx = BitVec.ofNat 64 3072
  rdx : reg st.data .rdx = x.B + BitVec.ofNat 64 208
  rdi : reg st.data .rdi = 0
  sums : ∀ o < 1536, st.data.dmem.get? (x.B + BitVec.ofNat 64 (192 + o)) = some (sumB v.nibs (v.inp t) o)

/-- **The sums copied**, and the slot's bound checked. -/
theorem task_acc (hx : x.Ok) (hp : Placed code k) {v : TaskEnv} (hv : v.Ok x.cenv x.R x.m0.dmem) {p : BitVec 64} (hb : Blk x p bs) {t : Nat} (ht : t < 2 ^ 64) {a : Nat → UInt8}
    {st : MachineState} (h : AtSums x k v p t a st) : Seg x bs (AtMul x k v p t a) st := by
  have hB := hx.fr_nw
  unfold NoWrap at hB
  have hs64 : t % v.cnt < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) ht
  obtain ⟨hr, hm, hl⟩ := got_call hx h.core.mem h.core.rsp (bs := bs) (l := "memcpy") (by decide) (by decide) (l' := "memcpy@GOTPCREL") (by decide) (ret := (Host.addrOf (k + 447)).toBitVec)
  have L0 : (Sym.load 0 16 8).eval (x.env st.data [(gotAddr "memcpy", 8)] [1] (Host.addrOf (k + 447)).toBitVec) = BitVec.ofNat 64 x.slots := ld rfl h.core.slots
  have L1 : (Sym.load 0 32 8).eval (x.env st.data [(gotAddr "memcpy", 8)] [1] (Host.addrOf (k + 447)).toBitVec) = p := ldW rfl h.core.ptr
  have e12 : (Sym.reg .r12).eval (x.env st.data [(gotAddr "memcpy", 8)] [1] (Host.addrOf (k + 447)).toBitVec) = BitVec.ofNat 64 (t % v.cnt) := h.ix.2
  refine hr.walk hx hp w437 h.core.pc hm ⟨trivial, rfl, trivial⟩ ⟨fun s1 ⟨h1, _, h3⟩ ↦ ?_, fun s1 ⟨h1, c1, h3⟩ ↦ ?_, trivial⟩
  · exact h.core.panic hx hp ((hr.stp hx h1 (L := [.rsp]) (by decide +kernel) (lim := []) (by decide +kernel) rfl).fix_rsp ((h1.regs .rsp (.ptr 0 8) (by decide +kernel)).trans h.core.rsp.symm))
      rfl h3 x594 (by simp [stopEntries])
  have lt : t % v.cnt < x.slots := by
    have := c1.1
    simp only [SBool.eval, e12, L0, CmpOp.apply, low_W64, BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs64, Nat.mod_eq_of_lt hx.small] at this
    simpa using this
  have r12 : reg s1.data .r12 = p + BitVec.ofNat 64 (3072 * (t % v.cnt)) := (h1.regs .r12 accS (by decide +kernel)).trans (by
    generalize x.env st.data [(gotAddr "memcpy", 8)] [1] (Host.addrOf (k + 447)).toBitVec = E at L1 e12
    have l1 : E.load 0 32 8 = p := L1
    have l2 : E.regs .r12 = BitVec.ofNat 64 (t % v.cnt) := e12
    simp only [accS, Sym.eval, BinOp.apply, low_W64, ext_W64, l1, l2, shiftCount_lit .W64 10 (by decide), acc_val])
  have t1 := hr.stpH hx h1 (L := [.rsp, .rdx, .rsi, .rdi, .r12]) (by decide +kernel) (by decide +kernel)
  refine copy_call hx (o := 192) (o' := 1744) (n := 1536) (i' := 447) h.core.mem t1 (M := .r12 :: csL) (by intro r; cases r <;> decide) (by decide) (by decide) (by decide) (by decide)
    h.core.rsp h.core.df (h3.1.trans hl) h3.2 ((h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)) (h1.regs .rdi (.ptr 0 192) (by decide +kernel))
    (h1.regs .rsi (.ptr 0 1744) (by decide +kernel)) (h1.regs .rdx (.lit 1536) (by decide +kernel)) fun s2 p2 t2 cp cs2 ↦ ?_
  have z2 : ∀ q, HZ x q ∨ LZ x 192 1536 q → BZ x q := fun q hq ↦ hq.elim HZ.bz (LZ.bz hx (by decide) (by decide))
  have c2 := h.core.next hx hb t2 (by decide) z2 p2
  have sums2 : ∀ o < 1536, s2.data.dmem.get? (x.B + BitVec.ofNat 64 (192 + o)) = some (sumB v.nibs (v.inp t) o) := fun o ho ↦ by
    have hz : ¬ HZ x (x.B + BitVec.ofNat 64 (1744 + o)) := fun ⟨i, hi, e⟩ ↦ by
      have e1 := (hx.fr_at (i := 1744 + o) (by omega)).1
      rw [e, (hx.fr_at (i := i) (by omega)).1] at e1
      omega
    have := h.sums o ho
    rw [add_off] at this
    exact (cp o ho).trans ((t1.same _ hz).trans this)
  -- Past the copy.
  have hr2 : Regs x bs s2.data.dmem [(x.cenv, 48)] [1] := .of_ro c2.mem.fr (by
    refine fun r hr ↦ ?_
    cases List.mem_singleton.1 hr
    exact hv.reg c2.mem hx (by simp [TaskEnv.objs]) (Nat.succ_pos _)) rfl
  have hm2 : Match (x.env s2.data [(x.cenv, 48)] [1] 0) s447 s2.data := by
    have b1 : (x.env s2.data [(x.cenv, 48)] [1] 0).base 1 = x.cenv := rfl
    have k1 : s2.data.regs.get64 .rbp = (Sym.ptr 1 0).eval (x.env s2.data [(x.cenv, 48)] [1] 0) := by simp only [Sym.eval, b1, ptr0]; exact c2.rbp
    have k2 : s2.data.regs.get64 .r13 = (Sym.ptr 0 1184).eval (x.env s2.data [(x.cenv, 48)] [1] 0) := (t2.regs .r13 rfl).trans h.r13
    exact match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨frame_known c2.rsp, k2, k1, trivial⟩ trivial trivial trivial
  refine hr2.walk hx hp w447 (ret := 0) c2.pc hm2 ⟨trivial, trivial⟩ ⟨fun s3 ⟨h4, _, p3⟩ ↦ .done _ (.inr ?_), trivial⟩
  have rbp3 : reg s3.data .rbp = reg s2.data .rbp := ((h4.regs .rbp (.ptr 1 0) (by decide +kernel)).trans (ptr0 _)).trans c2.rbp.symm
  have t3' := (hr2.stp hx h4 (L := [.rsp, .rax, .rcx, .rdx, .rdi, .rbp, .r13]) (by decide +kernel) (lim := [(0, 1728, 1744)]) (by decide +kernel) rfl).fix_rsp ((h4.regs .rsp (.ptr 0 8) (by decide +kernel)).trans c2.rsp.symm)
  have t3 : Stp [.rax, .rcx, .rdx, .rdi, .r13] (BZ x) s2 s3 := ⟨fun r hr ↦ by
    by_cases e : r = .rbp
    · rw [e, rbp3]
    · exact t3'.regs r (by revert hr e; cases r <;> decide), t3'.df, t3'.same, t3'.kept⟩
  refine ⟨(t2.ran hx z2).trans (t3.ran hx fun _ h ↦ h), c2.next hx hb t3 (by decide) (fun _ h ↦ h) p3, ((t3.regs .rbx rfl).trans (t2.regs .rbx rfl)).trans h.ix.1, lt,
    (t3.regs .r12 rfl).trans ((cs2 .r12 rfl).trans r12), ?_, h4.regs .rcx (.lit 3072) (by decide +kernel), h4.regs .rdx (.ptr 0 208) (by decide +kernel),
    h4.regs .rdi (.lit 0) (by decide +kernel), fun o ho ↦ ?_⟩
  · exact (h4.regs .rax (.load 1 40 8) (by decide +kernel)).trans (ldW rfl (hv.word c2.mem (a := x.cenv) (w := v.hv.toNat) (n := 48) (by simp [TaskEnv.ws]) (by simp [TaskEnv.objs]) (by decide)))
  · rw [hr2.same hx h4 (lim := [(0, 1728, 1744)]) (by decide +kernel) fun u hu b sz hg i h1' h2' e ↦ ?_]
    · exact sums2 o ho
    · cases List.mem_singleton.1 hu
      cases hg
      have e1 := (hx.fr_at (i := 192 + o) (by omega)).1
      have h1' : 1728 ≤ i := h1'
      have h2' : i < 1744 := h2'
      rw [e, (hx.fr_at (i := i) (by omega)).1] at e1
      omega

/-- **Task `t` adds `v.delta t` to its worker's vector**, or the run stops. -/
theorem task_ok (hx : x.Ok) (hp : Placed code k) (hstop : x.stop < 2 ^ 64) {v : TaskEnv} (hv : v.Ok x.cenv x.R x.m0.dmem) : TaskOk x k v.delta := by
  intro bs p t a st hb ht h
  have ht64 : t < 2 ^ 64 := by omega
  refine Seg.bind (task_div hx hp hv hb ht64 h) fun s1 ⟨c1, i1, _⟩ ↦ ?_
  refine Seg.bind (task_slice hx hp hv hb c1 i1) fun s2 c2 ↦ ?_
  refine Seg.bind (task_cols hx hp hv hb c2) fun s3 ⟨c3, i3, k3⟩ ↦ ?_
  refine Seg.bind (task_zero hx hp hv hb c3 i3 k3) fun s4 c4 ↦ ?_
  refine Seg.bind (task_fold hx hp hv hb c4) fun s5 c5 ↦ ?_
  refine Seg.bind (task_acc hx hp hv hb ht64 c5) fun s6 c6 ↦ ?_
  -- The products.
  have hlt := c6.lt
  have hpn := hb.noWrap
  unfold NoWrap at hpn
  have hlen : x.len = 3072 * x.slots := rfl
  have hin : ∀ i < 3072, 3072 * (t % v.cnt) + i < x.len := fun i hi ↦ by
    have : 3072 * (t % v.cnt + 1) ≤ 3072 * x.slots := Nat.mul_le_mul_left _ hlt
    omega
  have hcore := c6.core
  have offR : ∀ {b : BitVec 64} {n : Nat}, NoWrap b n → (∀ i < n, x.R (b + BitVec.ofNat 64 i)) → ∀ i < 3072,
      ¬ InRange b n (p + BitVec.ofNat 64 (3072 * (t % v.cnt)) + BitVec.ofNat 64 i) := fun {b n} hn hR i hi hq ↦ by
    obtain ⟨u, hu, e⟩ := addr_of_range ((Sym.inRange_iff hn).1 hq).1 ((Sym.inRange_iff hn).1 hq).2
    exact (hb.off _ (hin i hi)).2.2.1 (.inl (by rw [← add_off, e]; exact hR u hu))
  have hhv := hv.obj (v.hv, 24) (by simp [TaskEnv.objs])
  have hha := hv.obj (v.ha, 24 * v.hl) (by simp [TaskEnv.objs])
  have hwin : t / v.cnt < v.hl → WinOk x bs s6.data.dmem (v.ha + BitVec.ofNat 64 (24 * (t / v.cnt)), 24) := fun hc ↦
    (hv.win hcore.mem (r := (v.ha, 24 * v.hl)) (by simp [TaskEnv.objs])).sub (by show 24 * (t / v.cnt) + 24 ≤ 24 * v.hl; omega) (by decide)
  have h0 : MulIn x bs (sumB v.nibs (v.inp t)) v.hb (fun i ↦ a (3072 * (t % v.cnt) + i)) v.hv v.ha (p + BitVec.ofNat 64 (3072 * (t % v.cnt))) v.hl (t / v.cnt) s6 := {
    rsp := hcore.rsp
    fr := frW hx hcore.mem
    rax := c6.rax
    rbx := c6.rbx
    r12 := c6.r12
    lt := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ht64
    hlt := (hv.words (v.hv, 16, v.hl) (by simp [TaskEnv.ws])).2
    vec := hv.win hcore.mem (by simp [TaskEnv.objs])
    ptr := hv.word hcore.mem (a := v.hv) (w := v.ha.toNat) (n := 24) (by simp [TaskEnv.ws]) (by simp [TaskEnv.objs]) (by decide)
    len := hv.word hcore.mem (a := v.hv) (w := v.hl) (n := 24) (by simp [TaskEnv.ws]) (by simp [TaskEnv.objs]) (by decide)
    high := fun hc ↦ ⟨hwin hc, fun i hi ↦ by
      rw [add_off, hcore.mem.fix _ (.inl (hha.2.2 _ (by show _ < 24 * v.hl; omega)))]
      exact hv.hbs _ (by omega)⟩
    sums := c6.sums
    acc := ⟨fun i hi ↦ by rw [add_off, hcore.slot.bytes _ (hin i hi)]; rfl, by
      show NoWrap (p + BitVec.ofNat 64 (3072 * (t % v.cnt))) 3072
      have := hin 3071 (by decide)
      unfold NoWrap
      rw [Sym.toNat_add_ofNat _ _ (by omega)]
      omega, fun i hi ↦ by rw [add_off]; exact (hb.off _ (hin i hi)).1⟩
    wr := fun i hi ↦ by rw [add_off]; exact (hb.off _ (hin i hi)).2.1
    val := fun i hi ↦ by rw [add_off]; exact hcore.slot.bytes _ (hin i hi)
    off0 := fun i hi hq ↦ by rw [add_off] at hq; exact (hb.off _ (hin i hi)).2.2.2.1 (hx.fr_stk hq)
    off1 := offR hhv.2.1 hhv.2.2
    off2 := fun hc ↦ offR (hwin hc).noWrap fun i hi ↦ by rw [add_off]; exact hha.2.2 _ (by show _ < 24 * v.hl; omega) }
  refine Eventually.monoR (mul_loop hx hp h0 hcore.pc c6.rcx c6.rdx c6.rdi) fun s7 h7 ↦ h7.imp_right fun m7 ↦ ?_
  have hAn := h0.acc.noWrap
  have inA : ∀ q, InRange (p + BitVec.ofNat 64 (3072 * (t % v.cnt))) 3072 q → ∃ i < 3072, q = p + BitVec.ofNat 64 (3072 * (t % v.cnt) + i) := fun q hq ↦ by
    obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff hAn).1 hq).1 ((Sym.inRange_iff hAn).1 hq).2
    exact ⟨u, hu, add_off _ _ _⟩
  have keep : ∀ q, (∀ i < x.len, q ≠ p + BitVec.ofNat 64 i) → s7.data.dmem.get? q = s6.data.dmem.get? q := fun q hq ↦ m7.stp.same q fun h ↦ by
    obtain ⟨i, hi, e⟩ := inA q h
    exact hq _ (hin i hi) e
  have frk : ∀ i < 5384, s7.data.dmem.get? (x.B + BitVec.ofNat 64 i) = s6.data.dmem.get? (x.B + BitVec.ofNat 64 i) := fun i hi ↦ keep _ fun j hj e ↦
    (hb.off j hj).2.2.2.1 (e ▸ hx.fr_stk (hx.fr_at hi).2)
  have w : ∀ {o w : Nat}, o + 8 ≤ 5384 → WordAt s6.data.dmem (x.B + BitVec.ofNat 64 o) 8 w → WordAt s7.data.dmem (x.B + BitVec.ofNat 64 o) 8 w := fun ho hw ↦
    hw.of_agree fun i hi ↦ by rw [add_off]; exact frk _ (by omega)
  have sl : ∀ q, InRange x.sl 24 q → s7.data.dmem.get? q = s6.data.dmem.get? q := fun q hq ↦ keep _ fun j hj e ↦ (hb.off j hj).2.2.2.2 (e ▸ hq)
  have ws : ∀ {o w : Nat}, o + 8 ≤ 24 → WordAt s6.data.dmem (x.sl + BitVec.ofNat 64 o) 8 w → WordAt s7.data.dmem (x.sl + BitVec.ofNat 64 o) 8 w := fun ho hw ↦
    hw.of_agree fun i hi ↦ by rw [add_off]; exact sl _ (inRange_ofNat (by omega) (by decide))
  refine ⟨⟨m7.stp.same.mono fun q hq ↦ ?_, m7.stp.kept⟩, ⟨⟨m7.pc, (m7.stp.regs .rsp rfl).trans hcore.rsp, m7.stp.df.trans hcore.df, hcore.mem.step hx m7.stp.kept m7.stp.same fun q hq ↦ ?_⟩,
    (m7.stp.regs .r14 rfl).trans hcore.r14, (m7.stp.regs .r15 rfl).trans hcore.r15, w (by decide) hcore.slots, w (by decide) hcore.ptr, w (by decide) hcore.c2,
    fun q hq j hj ↦ w ?_ (hcore.mask q hq j hj), ⟨ws (by decide) hcore.slot.cap, ws (by decide) hcore.slot.ptr, ws (by decide) hcore.slot.len, fun i hi ↦ ?_⟩⟩⟩
  · obtain ⟨i, hi, rfl⟩ := inA q hq
    exact (hb.off _ (hin i hi)).2.1
  · obtain ⟨i, hi, rfl⟩ := inA q hq
    exact .inr ⟨fun h ↦ (hb.off _ (hin i hi)).2.2.2.1 (hx.fr_stk h), (hb.off _ (hin i hi)).2.2.1⟩
  · have : q.1 ≤ 120 := by revert q; decide
    omega
  · have hi : i < x.len := hi
    unfold TaskEnv.delta
    by_cases hd : i / 3072 = t % v.cnt
    · have hsp : 3072 * (t % v.cnt) + i % 3072 = i := by rw [← hd]; exact Nat.div_add_mod i 3072
      have := m7.acc (i % 3072) (Nat.mod_lt _ (by decide))
      rw [add_off, hsp, ite_eq_left (by have := Nat.mod_lt i (show 3072 > 0 by decide); omega)] at this
      rw [this, ite_eq_left hd]
    · rw [ite_eq_right hd]
      rw [m7.stp.same _ fun hq ↦ ?_, hcore.slot.bytes i hi]
      · simp
      · have := (Sym.inRange_iff hAn).1 hq
        have h1 := hin 3071 (by decide)
        rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at this
        omega

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
