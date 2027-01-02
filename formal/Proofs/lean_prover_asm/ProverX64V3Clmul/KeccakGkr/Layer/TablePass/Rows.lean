module

public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Block
public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.MapRun
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure1
public meta import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.ClaimWalks
import ProverAsm.Heavy

/-!
# `Layer::table`'s pass closure: the rows of a task (x86-64)

`blocks_go`: from the head of the blocks' loop (123) to its end (478), the task's `n` rows are in the buffer, two of each block (`rows_go`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.SlotSlices (wenv add_off ldW ld ptr0 at0)
open ProverX64V3Clmul.KeccakGkr.Value (Win Win.walk Win.byte)

@[expose] public section

/-- **A block to be mapped**: its address in R13, its place in the buffer in RBX. -/
structure MapSt [Kraken.Labels] (x : Cx) (W : TableModel) (T : TableEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t g : Nat) (m : MachineData) : Prop extends At x a (lBlk x T a t) v t m where
  buf : BufRows x a t (2 * g) m.dmem
  rbx : reg m .rbx = a + BitVec.ofNat 64 (76800 * g)
  r12 : reg m .r12 = a + BitVec.ofNat 64 (76800 * (g + 1))
  r14 : reg m .r14 = BitVec.ofNat 64 (g + 1)
  r15 : reg m .r15 = T.rowMaps + 240#64
  src : ∀ w < 12800, WordAt m.dmem (reg m .r13 + BitVec.ofNat 64 (8 * w)) 8 (WitLayer.blocksOf W.V (roundOf x W t) (x.M.r0 t / 2 + g) w).toNat
  rg : Rg x (some a) (.fix, reg m .r13, 102400)

/-- **A block mapped** (469): its two rows are in the buffer. -/
structure MapDone [Kraken.Labels] (x : Cx) (T : TableEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t g : Nat) (m : MachineData) : Prop extends At x a (lBlk x T a t) v t m where
  buf : BufRows x a t (2 * (g + 1)) m.dmem
  r12 : reg m .r12 = a + BitVec.ofNat 64 (76800 * (g + 1))
  r14 : reg m .r14 = BitVec.ofNat 64 (g + 1)

/-- **The task's rows in the buffer.** -/
structure RowsSt [Kraken.Labels] (x : Cx) (T : TableEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t : Nat) (m : MachineData) : Prop extends At x a (lBlk x T a t) v t m where
  buf : BufRows x a t (x.M.n t) m.dmem
  rbx : reg m .rbx = x.E.fold
  r14 : reg m .r14 = BitVec.ofNat 64 t
  r15 : reg m .r15 = BitVec.ofNat 64 (x.M.seg t)

/-- **Before the quad's rows are picked** (478). -/
structure QuadSt [Kraken.Labels] (x : Cx) (T : TableEnv) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (t : Nat) (m : MachineData) : Prop extends RowsSt x T a v t m where
  rcx : reg m .rcx = BitVec.ofNat 64 x.M.group

end

sym_walk w177 := run ProverSumsClosure1.code claimJt cuts 177 s177
sym_walk w189 := run ProverSumsClosure1.code claimJt cuts 189 frS
sym_walk w469 := run ProverSumsClosure1.code claimJt cuts 469 s469

public section

section
variable [Kraken.Labels] {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t g : Nat}

theorem TOk.mapsR (hx : TOk x P W T slots dst) : Rg x (some a) (.fix, T.rowMaps, 24576) :=
  have hn := hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rdR (by decide) hn fun _ hi ↦ hx.wr_rd (.inr (.inr (.inr (.inr (.inr (.inl (LibcWitness.inRange_ofNat hi (by unfold NoWrap at hn; have : rowMapsBytes = 24576 := rfl; omega))))))))

theorem TOk.maskR (hx : TOk x P W T slots dst) : Rg x (some a) (.fix, addrOf nibbleMask, 1) :=
  rdR (by decide) hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 fun _ hi ↦
    hx.wr_rd (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (LibcWitness.inRange_ofNat hi (by decide))))))))))

/-- The rows of block `g` are among the buffer's bytes. -/
theorem TOk.blkR (hx : TOk x P W T slots dst) (hb : Buf x bs a) (ht : t < x.c.stop) (hg : 2 * g < x.M.n t) : Rg x (some a) (.buf, a + BitVec.ofNat 64 (76800 * g), 76800) := by
  refine (hb.bufR hx.toOk).sub (by decide) ?_
  obtain ⟨h1, h2, h3, -⟩ := hx.task ht
  show _ ≤ 38400 * x.M.group
  omega

/-- A row of the table. -/
theorem TOk.row (hx : TOk x P W T slots dst) (i : Nat) :
    x.M.row t i = mapRowM W.mats (fun q ↦ (WitLayer.blocksOf W.V (roundOf x W t) (x.M.r0 t / 2 + i / 2) q).toNat) (i % 2) := by
  have : x.M.wr = tableWr W.mats W.V W.rounds := by rw [hx.hM]; rfl
  unfold PassModel.row
  rw [this]
  rfl

end

variable [Host] {k : Nat} {x : Cx} {P : PassModel} {W : TableModel} {T : TableEnv} {slots dst : BitVec 64} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ} {t g : Nat}

/-- **`memset(B + o, 0, n)`** on the locals above the words `l`. -/
theorem locset_go {WInv : DataMem → Prop} {p : Option (BitVec 64)} {l : List (Nat × BitVec 64)} (hx : x.Ok WInv) (hb : BufO x bs p) {st : MachineState}
    (hpc : st.pc = Kraken.label! "memset") (hrsp : rspOf st.data = x.B) (hdf : st.data.df = false) (h : Mem x p l st.data.dmem) {o n : Nat} (ho : 8 ≤ o) (hn0 : 0 < n) (hn : o + n ≤ x.F)
    (hl : ∀ w ∈ l, w.1 + 8 ≤ o) (hrdi : reg st.data .rdi = x.B + BitVec.ofNat 64 o) (hrdx : (reg st.data .rdx).toNat = n) :
    Eventually (x.tr bs) (fun s ↦ s.pc = retOf st.data ∧ rspOf s.data = x.B + 8#64 ∧ (∀ r, calleeSaved r = true → reg s.data r = reg st.data r) ∧ s.data.df = false ∧
      Mem x p l s.data.dmem ∧ ∀ κ, κ ≠ .loc → ∀ q, x.In p κ q → s.data.dmem.get? q = st.data.dmem.get? q) st := by
  obtain ⟨s1, s2, s3⟩ := hx.stacks (bs := bs) h hrsp
  have nw := hx.loc_nw
  unfold NoWrap at nw
  have hv : (x.B + BitVec.ofNat 64 o).toNat = x.B.toNat + o := Sym.toNat_add_ofNat _ _ (by omega)
  have hloc : ∀ q, InRange (x.B + BitVec.ofNat 64 o) n q → x.In p .loc q := fun q hq ↦ by
    show InRange x.B x.F q
    rw [Sym.inRange_iff (by omega), hv] at hq
    rw [Sym.inRange_iff nw]
    omega
  have hwr : ∀ q, InRange (x.B + BitVec.ofNat 64 o) n q → x.wr bs q := fun q hq ↦ (hx.rd_wr hb (hloc q hq)).2 (by decide)
  rw [← hrdi] at hwr hloc hv
  subst hrdx
  have R := X64.memsetR_claim (Rd := x.rd bs) (Wr := x.wr bs) hx.budget st.data ⟨⟨s2, fun i hi ↦ h.map .loc _ (hloc _ (LibcWitness.inRange_ofNat hi (by omega))),
    by unfold NoWrap; omega, by rw [hrsp]; unfold Apart; omega⟩, s1, hx.rule hrsp hdf, fun q hq ↦ (s3 q hq).1, fun q hq ↦ hq.elim (hwr q) fun hq ↦ (s3 q hq).2⟩
  rw [← hpc] at R
  refine Eventually.monoR R fun s ⟨h1, h2, ⟨⟨d, ⟨_, _, hs, hsv⟩, hd⟩, hk⟩, h3⟩ ↦ ?_
  have so : ∀ κ q, x.In p κ q → ¬ InRange (reg st.data .rdi) (reg st.data .rdx).toNat q → s.data.dmem.get? q = st.data.dmem.get? q := fun κ q hq hn ↦
    (hd q (hx.kd_low hb hrsp (by omega) hq)).trans (hs q hn)
  refine ⟨h1, by rw [h2, hrsp], hsv.1, h3, h.step hk (fun κ h' q hq ↦ so κ q hq fun hr ↦ ?_) (fun _ h ↦ h) fun w hw i hi ↦ ?_, fun κ hκ q hq ↦ so κ q hq fun hr ↦ hκ (hx.one hb hq (hloc q hr))⟩
  · have e := hx.one hb hq (hloc q hr)
    rcases h' with rfl | rfl <;> cases e
  · have hw' := hl w hw
    have hin : x.In p .loc (x.B + BitVec.ofNat 64 (w.1 + i)) := LibcWitness.inRange_ofNat (by omega) (by omega)
    refine so .loc _ hin fun hr ↦ ?_
    rw [Sym.inRange_iff (by omega), hv, Sym.toNat_add_ofNat _ _ (by omega)] at hr
    omega

/-- **The frame's table cleared**, before a block is mapped. -/
theorem clear_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) (hg : 2 * g < x.M.n t) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 177)) (h : SrcSt x W T a v t g st.data) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 189) ∧ MapSt x W T a v t g s.data) st := by
  have hF := hx.hF
  have hle := Nat.le_of_lt ht
  have gm : "memset" ∈ runtimeSyms := by decide
  obtain ⟨RB, eB⟩ := hx.buildR (some a)
  have RG := hx.toOk.gotR (p := some a) gm (by decide)
  obtain ⟨b0, -⟩ := eB _ _ h.body.mem
  have g0 := at0 (h.body.mem.got hx.toOk gm (by decide))
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (T.build, 8), (gotAddr "memset", 8)] [1, 2] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, T.build, 8), (.fix, gotAddr "memset", 8)]) ⟨hx.toOk.locR, RB, RG, trivial⟩ rfl
  have hm : Match (wenv st.data [(x.B, x.F), (T.build, 8), (gotAddr "memset", 8)] [1, 2] (Host.addrOf (k + 189)).toBitVec) s177 st.data :=
    match_ofMachine_ro ⟨hx.hF.symm, rfl, rfl, trivial⟩ ⟨h.rsp, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨(h.body.mem.load (v := T.build) (by simp [lBlk])).trans (ptr0 _).symm, trivial⟩
  refine W1.walk hx.toOk.lift hp w177 (ret := (Host.addrOf (k + 189)).toBitVec) hpc hm (by repeat' first | exact trivial | exact rfl | apply And.intro) ⟨fun s ⟨k1, _, k3⟩ ↦ ?_, trivial⟩
  obtain ⟨b1, o1⟩ := h.body.walk hx.toOk hb (l' := lBlk x T a t) hle (rs := [(.fix, T.build, 8), (.fix, gotAddr "memset", 8)]) ⟨hx.toOk.locR, RB, RG, trivial⟩ W1.wf k1
    (lim := [(0, 0, 8)]) (by decide +kernel) (by rw [hF]; rfl) (fun _ h ↦ h) (by rw [hF]; simp [lBlk, lLoop]) (fun κ hκ ↦ by cases κ <;> first | rfl | exact absurd rfl hκ)
  have hpc' : s.pc = Kraken.label! "memset" := k3.1.trans (by
    rw [show (Sym.load 2 0 8).eval _ = _ from ldW (b := gotAddr "memset") rfl g0]; exact Int64.ofBitVec_toBitVec _)
  have keep := stays_at k1 (L := [.rbp, .rbx, .r13]) (by decide +kernel)
  have sp : rspOf s.data = x.B := (k1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)
  refine (locset_go hx.toOk hb.opt hpc' sp (k1.df.trans h.df) b1.mem (o := 360) (n := 1024) (by decide) (by decide) (by rw [hF]; decide) (by simp [lBlk, lLoop])
    (k1.regs .rdi (.ptr 0 360) (by decide +kernel)) (by rw [show reg s.data .rdx = _ from k1.regs .rdx (.lit 1024) (by decide +kernel)]; rfl)).monoR
    fun s' ⟨p1, p2, p3, p4, m2, o2⟩ ↦ ?_
  have cs : ∀ g, calleeSaved g = true → reg s'.data g = reg s.data g := p3
  have e13 : reg s'.data .r13 = reg st.data .r13 := (cs _ rfl).trans (keep _ (by simp))
  have all : ∀ κ, κ ≠ .loc → ∀ q, x.In (some a) κ q → s'.data.dmem.get? q = st.data.dmem.get? q := fun κ hκ q hq ↦ (o2 κ hκ q hq).trans (o1 κ hκ q hq)
  have hgr : 2 * g ≤ x.M.group := by have := (hx.task ht).2.2.1; omega
  refine ⟨p1.trans k3.2, ⟨⟨p2, p4, (cs _ rfl).trans ((keep _ (by simp)).trans h.rbp), m2, b1.slot.agree hx.toOk (o2 .slot (by decide)), b1.tab.agree hx.toOk hle (o2 .tab (by decide))⟩,
    h.buf.agree hx.toOk hgr (all .buf (by decide)), (cs _ rfl).trans ((keep _ (by simp)).trans h.rbx), ?_, ?_, ?_, fun w hw ↦ ?_, e13 ▸ h.rg⟩⟩
  · refine (cs _ rfl).trans ((k1.regs .r12 (.bin .add .W64 (.reg .rbx) (.lit 76800)) (by decide +kernel)).trans ?_)
    refine (ProverAsm.Bus.X64.Sort.ev_add _ _).trans ((congrArg (· + BitVec.ofNat 64 76800) h.rbx).trans ?_)
    rw [add_off, Nat.mul_succ]
  · refine (cs _ rfl).trans ((k1.regs .r14 (.bin .add .W64 (.reg .r14) (.lit 1)) (by decide +kernel)).trans (RowsSums.nv_add (y := 1) (show _ = BitVec.ofNat 64 g from h.r14) rfl))
  · refine (cs _ rfl).trans ((k1.regs .r15 (.bin .add .W64 (.lit 240) (.load 1 0 8)) (by decide +kernel)).trans ?_)
    refine (ProverAsm.Bus.X64.Sort.ev_add _ _).trans ((congrArg (BitVec.ofNat 64 240 + ·) (ld (b := T.build) rfl b0)).trans ?_)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
  · rw [e13]
    exact (h.src w hw).of_agree fun i hi ↦ by rw [add_off]; exact all .fix (by decide) _ (h.rg.2.2 _ (by show _ < 102400; omega))

/-- **A block's two rows.** -/
theorem map_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) (hg : 2 * g < x.M.n t) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 189)) (h : MapSt x W T a v t g st.data) :
    Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 469) ∧ MapDone x T a v t g s.data) st := by
  have hle := Nat.le_of_lt ht
  have W1 := h.toAt.win hx hb
  refine W1.walk hx.toOk.lift hp w189 (ret := 0) hpc (frM hx h.rsp) (by ats) ⟨fun s ⟨k1, _, k3⟩ ↦ ?_, trivial⟩
  obtain ⟨A, q1, kp⟩ := h.toAt.still hx hle W1.wf k1 (by decide +kernel) (L := [.rbx, .r12, .r13, .r14, .r15]) (by decide +kernel)
  have e13 := kp .r13 (by simp)
  let J : BlkJob := ⟨x.B, reg st.data .r13, T.rowMaps, a + BitVec.ofNat 64 (76800 * g), W.mats, fun q ↦ (WitLayer.blocksOf W.V (roundOf x W t) (x.M.r0 t / 2 + g) q).toNat⟩
  have RD := hx.blkR hb ht hg
  have W2 : Win (x.rd bs) (x.wr bs) s.data.dmem J.regs [1, 2, 4] := by
    have := A.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, reg st.data .r13, 102400), (.fix, T.rowMaps, 24576), (.buf, a + BitVec.ofNat 64 (76800 * g), 76800),
      (.fix, addrOf nibbleMask, 1)]) ⟨hx.toOk.locR, h.rg, hx.mapsR, RD, hx.maskR, trivial⟩ (ro := [1, 2, 4]) rfl
    rw [hx.hF] at this
    exact this
  have hI : J.In s.data.dmem := by
    refine ⟨fun w hw ↦ (h.src w hw).of_agree fun i _ ↦ q1 _, fun u hu o ho i hi ↦ ?_, ?_⟩
    · refine A.body.mem.rd hx.toOk (hx.inv.2.2.2.2.2.2.2.2.2.1 u hu o ho i hi) fun j hj ↦ ?_
      refine hx.wr_rd (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
      rw [add_off]
      have hn := hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold NoWrap at hn
      have e : rowMapsBytes = 24576 := rfl
      exact LibcWitness.inRange_ofNat (by omega) (by omega)
    · have hm := hx.maskR (a := a)
      have b := hx.inv.2.2.2.2.2.2.2.2.2.2.2.1 0 (by decide)
      rw [BitVec.add_zero] at b
      have f := A.body.mem.fix (addrOf nibbleMask) (by have := hm.2.2 0 Nat.one_pos; rwa [BitVec.add_zero] at this)
      rw [f, hx.toOk.same _ (.inl (hx.wr_rd (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by
        have := LibcWitness.inRange_ofNat (a := addrOf nibbleMask) (i := 0) (n := 1) (by decide) (by decide)
        rwa [BitVec.add_zero] at this)))))))))))]
      exact b
  have hB : J.Base s.data := ⟨A.rsp, (kp _ (by simp)).trans h.rbx, (kp _ (by simp)).trans h.r15, hx.al⟩
  refine (rows_go hp hx.toOk.lift W2 hI hB k3 (k1.regs .rax (.lit 0) (by decide +kernel)) e13).monoR fun s' ⟨p1, hA⟩ ↦ ?_
  have nc := hA.regs
  have hwr : ∀ q, J.Wrote q → x.In (some a) .loc q ∧ (∃ i, (72 ≤ i ∧ i < 104 ∨ 168 ≤ i ∧ i < 1384) ∧ q = x.B + BitVec.ofNat 64 i) ∨
      x.In (some a) .buf q ∧ ∃ i < 76800, q = a + BitVec.ofNat 64 (76800 * g + i) := by
    rintro q (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact .inl ⟨LibcWitness.inRange_ofNat (by rw [hx.hF]; omega) (by rw [hx.hF]; omega), i, hi, rfl⟩
    · exact .inr ⟨RD.2.2 i hi, i, hi, add_off _ _ _⟩
  have oth : ∀ κ, κ ≠ .loc → κ ≠ .buf → ∀ q, x.In (some a) κ q → s'.data.dmem.get? q = s.data.dmem.get? q := fun κ n1 n2 q hq ↦ hA.same q fun hw ↦ by
    rcases hwr q hw with ⟨h', -⟩ | ⟨h', -⟩
    · exact n1 (hx.toOk.one hb.opt hq h')
    · exact n2 (hx.toOk.one hb.opt hq h')
  have nwL := hx.toOk.loc_nw
  have nwB := hb.noWrap
  rw [hx.hF] at nwL
  unfold NoWrap at nwL nwB
  have hgr : 2 * (g + 1) ≤ x.M.group := by have := (hx.task ht).1; have := (hx.task ht).2.2.1; omega
  have hbb : bufBytes x.M = 38400 * x.M.group := rfl
  have M1 : Mem x (some a) (lBlk x T a t) s'.data.dmem := by
    refine A.body.mem.step hA.kept (fun κ h' ↦ oth κ (by rcases h' with rfl | rfl <;> decide) (by rcases h' with rfl | rfl <;> decide)) (fun _ h ↦ h) fun w hw i hi ↦ hA.same _ fun hq ↦ ?_
    have hw' : w.1 + 8 ≤ 72 ∨ 104 ≤ w.1 ∧ w.1 + 8 ≤ 168 := by
      have : ∀ w ∈ lBlk x T a t, w.1 + 8 ≤ 72 ∨ 104 ≤ w.1 ∧ w.1 + 8 ≤ 168 := by simp [lBlk, lLoop]
      exact this w hw
    rcases hwr _ hq with ⟨-, j, hj, e⟩ | ⟨h', -⟩
    · have e := congrArg BitVec.toNat e
      rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e
      omega
    · have hl : x.In (some a) .loc (x.B + BitVec.ofNat 64 (w.1 + i)) := LibcWitness.inRange_ofNat (by rw [hx.hF]; omega) (by rw [hx.hF]; omega)
      exact absurd (hx.toOk.one hb.opt hl h') (by decide)
  refine ⟨p1, ⟨⟨(nc .rsp rfl).trans A.rsp, hA.df.trans A.df, (nc .rbp rfl).trans A.rbp, M1, A.body.slot.agree hx.toOk (oth .slot (by decide) (by decide)),
    A.body.tab.agree hx.toOk hle (oth .tab (by decide) (by decide))⟩, fun i hi w hw ↦ ?_, (nc .r12 rfl).trans ((kp _ (by simp)).trans h.r12), (nc .r14 rfl).trans ((kp _ (by simp)).trans h.r14)⟩⟩
  by_cases hi' : i < 2 * g
  · refine ((h.buf i hi' w hw).of_agree fun o _ ↦ q1 _).of_agree fun o ho ↦ hA.same _ fun hq ↦ ?_
    have hin := buf_in hx.toOk (x := x) (a := a) (i := i) (w := w) (o := o) (by omega) hw ho
    rcases hwr _ hq with ⟨h', -⟩ | ⟨-, j, hj, e⟩
    · exact absurd (hx.toOk.one hb.opt hin h') (by decide)
    · rw [add_off] at e
      have e := congrArg BitVec.toNat e
      rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at e
      omega
  · obtain ⟨b, hb', rfl⟩ : ∃ b < 2, i = 2 * g + b := ⟨i - 2 * g, by omega, by omega⟩
    have := hA.word hb' hw
    rw [hx.row, show (2 * g + b) / 2 = g by omega, show (2 * g + b) % 2 = b by omega]
    rw [show 38400 * (2 * g + b) + 8 * w = 76800 * g + (38400 * b + 8 * w) by omega, ← add_off]
    exact this

omit [Host] in
/-- The last block is the one at whose end the buffer's place is the rows' end. -/
theorem last_block {A g n G : Nat} (hA : A + 38400 * G ≤ 2 ^ 64) (hn : n ≤ G) (h2 : 2 ∣ n) (hg : 2 * g < n) (h : (A + 76800 * (g + 1)) % 2 ^ 64 = (A + 76800 * (n / 2)) % 2 ^ 64) :
    2 * (g + 1) = n := by
  obtain ⟨m, rfl⟩ := h2
  rw [Nat.mul_div_cancel_left m (by decide)] at h
  by_contra hne
  have h1 : g + 1 < m := by clear h; omega
  have h2 : A + 76800 * m ≤ 2 ^ 64 := by clear h; omega
  have h4 : A + 76800 * (g + 1) < 2 ^ 64 := by clear h; omega
  rw [Nat.mod_eq_of_lt h4] at h
  rcases Nat.lt_or_eq_of_le h2 with h3 | h3
  · rw [Nat.mod_eq_of_lt h3] at h; omega
  · rw [h3, Nat.mod_self] at h; omega

omit [Host] in
theorem more_blocks {A g n : Nat} (h2 : 2 ∣ n) (hg : 2 * g < n) (h : ¬ (A + 76800 * (g + 1)) % 2 ^ 64 = (A + 76800 * (n / 2)) % 2 ^ 64) :
    2 * (g + 1) < n := by
  obtain ⟨m, rfl⟩ := h2
  rw [Nat.mul_div_cancel_left m (by decide)] at h
  have : g + 1 ≠ m := fun e ↦ h (by rw [e])
  clear h
  omega

/-- **The end of a block**: the next one's head, or the quad. -/
theorem turn_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) (hg : 2 * g < x.M.n t) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 469)) (h : MapDone x T a v t g st.data) :
    Eventually (x.tr bs) (fun s ↦ 2 * (g + 1) < x.M.n t ∧ s.pc = Host.addrOf (k + 123) ∧ BlkSt x T a v t (g + 1) s.data ∨
      2 * (g + 1) = x.M.n t ∧ s.pc = Host.addrOf (k + 478) ∧ QuadSt x T a v t s.data) st := by
  have hle := Nat.le_of_lt ht
  obtain ⟨n1, n2, n3, -⟩ := hx.task ht
  have nwB : a.toNat + 38400 * x.M.group ≤ 2 ^ 64 := hb.noWrap
  obtain ⟨RG, eG⟩ := hx.toOk.groupFR (some a)
  obtain ⟨g0, -⟩ := eG _ _ h.body.mem
  have W1 : Win (x.rd bs) (x.wr bs) st.data.dmem [(x.B, x.F), (x.E.groupF, 8)] [1] :=
    h.body.mem.win hx.toOk hb.opt (rs := [(.loc, x.B, x.F), (.fix, x.E.groupF, 8)]) ⟨hx.toOk.locR, RG, trivial⟩ rfl
  have hm : Match (wenv st.data [(x.B, x.F), (x.E.groupF, 8)] [1] 0) s469 st.data := match_ofMachine_ro ⟨hx.hF.symm, rfl, trivial⟩ ⟨h.rsp, trivial⟩ trivial trivial
    ⟨(h.body.mem.load (v := x.E.groupF) (by simp [lBlk])).trans (ptr0 _).symm, trivial⟩
  have bv : ∀ c, 76800 * c ≤ 38400 * x.M.group → (a + BitVec.ofNat 64 (76800 * c)).toNat = (a.toNat + 76800 * c) % 2 ^ 64 := fun c hc ↦ by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have l : ∀ {o : Nat} {y : BitVec 64}, (o, y) ∈ lBlk x T a t → (Sym.load 0 o 8).eval (wenv st.data [(x.B, x.F), (x.E.groupF, 8)] [1] 0) = y := fun h' ↦ h.body.mem.load h'
  have lg : (Sym.load 1 0 8).eval (wenv st.data [(x.B, x.F), (x.E.groupF, 8)] [1] 0) = BitVec.ofNat 64 x.M.group := ld rfl g0
  have f12 : (Sym.reg .r12).eval (wenv st.data [(x.B, x.F), (x.E.groupF, 8)] [1] 0) = a + BitVec.ofNat 64 (76800 * (g + 1)) := h.r12
  have wf := W1.wf (ret := 0)
  refine W1.walk hx.toOk.lift hp w469 (ret := 0) hpc hm (by ats) ?_
  generalize hE : wenv st.data [(x.B, x.F), (x.E.groupF, 8)] [1] 0 = E at l lg f12 hm
  have e12 : ((Sym.reg .r12).eval E).toNat = (a.toNat + 76800 * (g + 1)) % 2 ^ 64 := by rw [f12]; exact bv _ (by omega)
  have l144 : (Sym.load 0 144 8).eval E = a + BitVec.ofNat 64 (76800 * (x.M.n t / 2)) := l (by simp [lBlk])
  have e144 : ((Sym.load 0 144 8).eval E).toNat = (a.toNat + 76800 * (x.M.n t / 2)) % 2 ^ 64 := by rw [l144]; exact bv _ (by omega)
  have l40 : (Sym.load 0 40 8).eval E = x.E.fold := l (by simp [lBlk, lLoop])
  have l152 : (Sym.load 0 152 8).eval E = BitVec.ofNat 64 (x.M.seg t) := l (by simp [lBlk])
  have l136 : (Sym.load 0 136 8).eval E = T.layer := l (by simp [lBlk])
  refine ⟨fun s ⟨k1, c1, k3⟩ ↦ .done _ (.inl ?_), fun s ⟨k1, c1, k3⟩ ↦ .done _ (.inr ?_), trivial⟩
  all_goals ev [e12, e144] at c1
  · obtain ⟨A, q, kp⟩ := h.toAt.still hx hle wf (hE ▸ k1) (by decide +kernel) (L := [.r14]) (by decide +kernel)
    have B : BufRows x a t (2 * (g + 1)) s.data.dmem := h.buf.agree hx.toOk (by omega) fun q' _ ↦ q q'
    have e1 : reg s.data .rbx = _ := (k1.regs .rbx (.reg .r12) (by decide +kernel)).trans f12
    have e2 : reg s.data .r15 = _ := (k1.regs .r15 (.load 0 152 8) (by decide +kernel)).trans l152
    have e3 : reg s.data .rcx = _ := (k1.regs .rcx (.load 0 136 8) (by decide +kernel)).trans l136
    exact ⟨more_blocks (n1.elim (fun e ↦ ⟨1, e⟩) fun e ↦ ⟨2, e⟩) hg c1, k3, ⟨⟨A, B, e1, (kp _ (by simp)).trans h.r14⟩, e2, e3⟩⟩
  · obtain ⟨A, q, -⟩ := h.toAt.still hx hle wf (hE ▸ k1) (by decide +kernel) (L := []) (by decide +kernel)
    have hn : 2 * (g + 1) = x.M.n t := last_block nwB n3 (n1.elim (fun e ↦ ⟨1, e⟩) fun e ↦ ⟨2, e⟩) hg c1
    have B : BufRows x a t (x.M.n t) s.data.dmem := by
      rw [← hn]
      exact h.buf.agree hx.toOk (hn ▸ n3) fun q' _ ↦ q q'
    have e1 : reg s.data .rbx = _ := (k1.regs .rbx (.load 0 40 8) (by decide +kernel)).trans l40
    have e2 : reg s.data .r15 = _ := (k1.regs .r15 (.load 0 152 8) (by decide +kernel)).trans l152
    have e3 : reg s.data .rcx = _ := (k1.regs .rcx (.load 1 0 8) (by decide +kernel)).trans lg
    have e4 : reg s.data .r14 = _ := (k1.regs .r14 (.load 0 32 8) (by decide +kernel)).trans (l (y := BitVec.ofNat 64 t) (by simp [lBlk, lLoop]))
    exact ⟨hn, k3, ⟨A, B, e1, e4, e2⟩, e3⟩

/-- **The blocks of a task.** -/
theorem blocks_go (hx : TOk x P W T slots dst) (hb : Buf x bs a) (hp : Placed ProverSumsClosure1.code k) (ht : t < x.c.stop) : ∀ (n g : Nat), 2 * (g + n + 1) = x.M.n t →
    ∀ {st : MachineState}, st.pc = Host.addrOf (k + 123) → BlkSt x T a v t g st.data →
      Eventually (x.tr bs) (fun s ↦ s.pc = Host.addrOf (k + 478) ∧ QuadSt x T a v t s.data) st := by
  have one : ∀ g, 2 * g < x.M.n t → ∀ {st : MachineState}, st.pc = Host.addrOf (k + 123) → BlkSt x T a v t g st.data →
      Eventually (x.tr bs) (fun s ↦ 2 * (g + 1) < x.M.n t ∧ s.pc = Host.addrOf (k + 123) ∧ BlkSt x T a v t (g + 1) s.data ∨
        2 * (g + 1) = x.M.n t ∧ s.pc = Host.addrOf (k + 478) ∧ QuadSt x T a v t s.data) st := fun g hg _ hpc h ↦
    (src_go hx hb hp ht hg hpc h).bindR fun _ ⟨p1, h1⟩ ↦ (clear_go hx hb hp ht hg p1 h1).bindR fun _ ⟨p2, h2⟩ ↦ (map_go hx hb hp ht hg p2 h2).bindR fun _ ⟨p3, h3⟩ ↦
      turn_go hx hb hp ht hg p3 h3
  intro n
  induction n with
  | zero => intro g hg _ hpc h; exact (one g (by omega) hpc h).monoR fun s hs ↦ hs.elim (fun h ↦ by omega) fun h ↦ h.2
  | succ n ih => intro g hg _ hpc h; exact (one g (by omega) hpc h).bindR fun s hs ↦ hs.elim (fun h ↦ ih (g + 1) (by omega) h.2.1 h.2.2) fun h ↦ by omega

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
