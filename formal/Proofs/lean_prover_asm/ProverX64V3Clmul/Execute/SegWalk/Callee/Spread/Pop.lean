module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Body
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Erase
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Probe
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Pure

/-!
# `Segment::spread` (x86-64): the head, the pop, the probe, a cell without links

- `top_step`: from the head (`29`) with a stack not empty, the pop (`34`).
- `pop_probe`: from the pop, the hit (`83`) at the bucket `find` names, or the miss (`114`).
- `miss_step`: the miss, a pass with no cell at the free (`241`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentSpread (code)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.Links (OkAt)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn)
open ProverX64V3Clmul.Execute.SegWalk.ReadK (walk_exp)
open ProverX64V3Clmul.Execute.WalkMem.Spread (hashS keyS h2L bucketA eval_hashS h2At_of_h2L
  hasEmpty_of_gen links_nil_of_find popA_arith reverse_cons_last reverse_cons_lt ofNat_ne_zero
  eval_load8 VecHdr.block_of_ne VecHdr.block_of_eq vec_word)
open ProverX64V3Clmul.Pool.Fixups (load_eval H2At)
open ProverAsm.Model.Segments (SegMem foldHash h2)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **After the pop** of `p`: the head's facts with the stack `todo`, and the links' probe's. -/
structure Popped [Kraken.Labels] (c : SCtx) (x : St) (th : VecHdr) (todo : List Nat) (p : Nat)
    (m : MachineData) : Prop extends Head c x th todo m where
  probe : ProbeAt c.E c.F c.sa c.vp x.h.x.linkCtrl x.h.x.links p m

variable [Host]

/-- The hit: at `83`, R8 the bucket `I` that `find` names, R9 its end. -/
def PopHit (c : SCtx) (k : Nat) (s : SegMem GPow) (p : Nat) (todo : List Nat) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (k + 83) ∧ ∃ x th I, x.s = s ∧ Popped c x th todo p st.data ∧
    x.h.x.links.find p = some I ∧ reg st.data .r8 = BitVec.ofNat 64 I ∧
    reg st.data .r9 = x.h.x.linkCtrl - BitVec.ofNat 64 (32 * I)

/-- The miss: at `114`, `find` finding nothing, R10 `-1`. -/
def PopMiss (c : SCtx) (k : Nat) (s : SegMem GPow) (p : Nat) (todo : List Nat) (st : MachineState) :
    Prop :=
  st.pc = Host.addrOf (k + 114) ∧ ∃ x th, x.s = s ∧ Popped c x th todo p st.data ∧
    x.h.x.links.find p = none ∧ reg st.data .r10 = BitVec.ofNat 64 (2 ^ 64 - 1)

end

public section

section
variable [Kraken.Labels] {c : SCtx} {x : St} {th : VecHdr} {todo : List Nat} {p : Nat}
  {tmp : List Region} {m m' : MachineData}

/-- The same memory keeps the head's facts. -/
theorem Head.of_mem (h : Head c x th todo m) (P : c.Pre) (hd : m'.dmem = m.dmem)
    (hr : rspOf m' = rspOf m) (h14 : reg m' .r14 = reg m .r14) (hdf : m'.df = m.df) :
    Head c x th todo m' :=
  ⟨h.inv.of_same P hd hdf, hr.trans h.rsp, h14.trans h.r14, hd ▸ h.fix, hd ▸ h.stack, hd ▸ h.lp⟩

/-- What the probe keeps keeps the pop's facts. -/
theorem Popped.of_same (h : Popped c x th todo p m) (P : c.Pre) (hs : Same m m') :
    Popped c x th todo p m' :=
  ⟨h.toHead.of_mem P hs.mem hs.rsp hs.r14 hs.df, h.probe.of_same hs⟩

omit [Kraken.Labels] in
/-- **The stack across a leaf or call** that keeps its header's words and its block. -/
theorem StackAt.keep {d d' : DataMem} (h : StackAt c th todo d)
    (hw : ∀ o n, o = 40 ∨ o = 48 → fw c d o n → fw c d' o n)
    (hb : ∀ q, InRegions (th.block 4) q → d'.get? q = d.get? q) : StackAt c th todo d' :=
  ⟨hw 40 _ (.inl rfl) h.cap, hw 48 _ (.inr rfl) h.ptr, h.le, h.lt,
    h.vec.keep (by simpa using h.le) hb, h.cells⟩

omit [Kraken.Labels] in
/-- A stack with a cell has a block. -/
theorem StackAt.block {d : DataMem} (h : StackAt c th todo d) (hne : todo ≠ []) :
    th.block 4 = [(th.ptr, 4 * th.cap.toNat)] := by
  refine VecHdr.block_of_ne fun h0 ↦ hne ?_
  have := h.le
  rw [h0] at this
  exact List.length_eq_zero_iff.1 (by simpa using this)

/-- The links' table's words. -/
theorem link_words (h : SInv c x tmp m) :
    WordAt m.dmem (c.sa + BitVec.ofNat 64 152) 8 x.h.x.linkCtrl.toNat ∧
      WordAt m.dmem (c.sa + BitVec.ofNat 64 160) 8 x.h.x.links.mask := by
  have hl := h.held.full.seg.links.hdr
  refine ⟨hl.ptr, ?_⟩
  have := hl.mask
  rwa [show c.sa + 152#64 + 8#64 = c.sa + BitVec.ofNat 64 160 by rw [BitVec.add_assoc]; rfl] at this

/-- **A part of the links' table's block** is a further region. -/
theorem SInv.table_off (h : SInv c x tmp m) (P : c.Pre) (hm0 : x.h.x.links.mask ≠ 0) {o k : Nat}
    (hk : o + k ≤ 32 * (x.h.x.links.mask + 1) + x.h.x.links.mask + 17) (hk0 : 0 < k) :
    Off c.F c.sa m.dmem ((tableBlk x.h).1 + BitVec.ofNat 64 o) k :=
  (h.offBlk P (tableBlk_mem hm0)).sub (by simp only [tableBlk]; omega) hk0

/-- The links' table's block is the run's. -/
theorem SInv.tabE (h : SInv c x tmp m) (P : c.Pre) (hm0 : x.h.x.links.mask ≠ 0) {o k : Nat}
    (hk : o + k ≤ 32 * (x.h.x.links.mask + 1) + x.h.x.links.mask + 17) :
    ∀ i < k, c.E.Rd m.dmem ((tableBlk x.h).1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun _ hi ↦
  (h.blkE P (tableBlk_mem hm0) (inRange_of_off (h.offBlk P (tableBlk_mem hm0)).2.1 (by simp only [tableBlk]; omega) (Hints.inRange_off0 hi))).1

omit [Kraken.Labels] in
/-- A control byte, `o` on from the control bytes, as an offset in the table's block. -/
theorem ctrl_eq_base (h : SegHdrs) (o : Nat) : h.x.linkCtrl + BitVec.ofNat 64 o =
    (tableBlk h).1 + BitVec.ofNat 64 (32 * (h.x.links.mask + 1) + o) := by
  simp only [tableBlk]
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← eq_base_add]

omit [Kraken.Labels] in
/-- A bucket as an offset in the table's block. -/
theorem bucket_eq_base (h : SegHdrs) {I : Nat} (hI : I ≤ h.x.links.mask) :
    bucketA h.x.linkCtrl I =
      (tableBlk h).1 + BitVec.ofNat 64 (32 * (h.x.links.mask + 1) - 32 * (I + 1)) :=
  sub_eq_base_add h.x.linkCtrl (by omega)

/-- **A group of the links' control bytes** is a further region: of the table's block, or the empty
table's static group. -/
theorem SInv.grp_off (h : SInv c x tmp m) (P : c.Pre) {pos : Nat} (hp : pos ≤ x.h.x.links.mask) :
    Off c.F c.sa m.dmem (x.h.x.linkCtrl + BitVec.ofNat 64 pos) 16 := by
  by_cases hm0 : x.h.x.links.mask = 0
  · obtain rfl : pos = 0 := by omega
    rw [add0]
    have he : x.h.x.linkCtrl ∈ emptyCtrls x.h := by simp [emptyCtrls, hm0]
    obtain ⟨hnw, -, -, -, hap, -, -⟩ := h.held.empty _ he
    refine h.off_of P hnw (by decide) fun p hp ↦ ?_
    obtain ⟨-, h2, h3⟩ := (h.onTop P).foot (.inr (.inr ⟨_, he, hp⟩))
    refine ⟨h3, h2, fun hs ↦ not_inRange_of_apart' hnw (h.held.disj.1 _ List.mem_cons_self)
      (hap _ List.mem_cons_self) hp hs⟩
  · rw [ctrl_eq_base]
    exact h.table_off P hm0 (by omega) (by decide)

/-- A group of the links' control bytes is the run's to read. -/
theorem SInv.grpE (h : SInv c x tmp m) (P : c.Pre) {pos : Nat} (hp : pos ≤ x.h.x.links.mask) :
    ∀ i < 16, c.E.Rd m.dmem (x.h.x.linkCtrl + BitVec.ofNat 64 pos + BitVec.ofNat 64 i) := by
  by_cases hm0 : x.h.x.links.mask = 0
  · obtain rfl : pos = 0 := by omega
    rw [add0]
    exact fun i hi ↦ P.acc.seg.empty _ (h.empty _ (by simp [emptyCtrls, hm0])) _ _ (Hints.inRange_off0 hi)
  · rw [ctrl_eq_base]
    exact h.tabE P hm0 (by omega)

/-- **The links' probe's facts** in a state of the run: RAX the control bytes, RSI the mask, EDX the
cell, XMM0 its `h2`. -/
theorem SInv.probeAt (h : SInv c x tmp m) (P : c.Pre) (hr : rspOf m = c.F + 8#64)
    (h14 : reg m .r14 = c.sa) (hrax : reg m .rax = x.h.x.linkCtrl)
    (hrsi : reg m .rsi = BitVec.ofNat 64 x.h.x.links.mask) (hrdx : (reg m .rdx).toNat % 2 ^ 32 = p)
    (hh2 : H2At (m.zmms.get512 .mm0) (h2 (foldHash p)).toNat) :
    ProbeAt c.E c.F c.sa c.vp x.h.x.linkCtrl x.h.x.links p m := by
  have H := h.held.full
  refine ⟨h.base P, hr, h14, hrax, hrsi, hrdx, hh2, H.seg.links.hdr.ctrlBytes,
    fun pos hpos ↦ h.grp_off P hpos, fun I hI hf ↦ ⟨?_, (H.seg.links.full I hI hf).1⟩,
    fun pos hpos j hj hf ↦ ?_, ?_, P.envE, fun pos hpos ↦ h.grpE P hpos, fun I hI hf ↦ ?_⟩
  · rw [bucket_eq_base x.h hI]
    exact h.table_off P (mask_ne_of_full H.linksGen hI hf) (by omega) (by decide)
  · obtain ⟨g, -, hm, -, hc, -, -, mp, hgr, -⟩ := H.linksGen
    have := hgr.shape.ctrl_full (hm ▸ hpos) hj (by show (g.ctrl _).toNat < 0x80; rw [hc]; exact hf)
    simp only [hc, hm] at this
    rw [← this]
    exact hf
  · have := ProverX64V3Clmul.Pool.Fixups.wordAt_lt (link_words h).2
    exact this.trans_eq (by norm_num)
  · rw [bucket_eq_base x.h hI]
    exact h.tabE P (mask_ne_of_full H.linksGen hI hf) (by omega)

/-- A quotient test of a word against itself. -/
theorem eval_zTest {env : Env} {y : Sym} {n : Nat} (hy : y.eval env = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) : (zTest y).eval env = decide (n = 0) := by
  simp only [zTest, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    hy]
  by_cases h : n = 0
  · subst h; rfl
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    exact ofNat_ne_zero (by omega) hn

end

variable [Host] {c : SCtx} {k : Nat} {todo : List Nat} {p : Nat} {s : SegMem GPow}

/-- **To the pop.** -/
theorem top_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) {st : MachineState}
    (h : AtHead c k s (p :: todo) st) :
    Eventually c.E.tr (AtTop c k s (p :: todo)) st := by
  obtain ⟨hpc, x, th, rfl, H⟩ := h
  let env := senv c.F c.sa c.vp st.data [] []
  have hwf : env.WFRo := H.inv.wf0 P
  have hin : OIn c.E env := P.env_in .nil
  have hm : Match env plainS st.data := match_body trivial H.rsp H.r14 trivial trivial trivial
  have hb0 : env.base 0 = c.F := senv_base0
  have hl : (Sym.load 0 8 8).eval env = BitVec.ofNat 64 (p :: todo).length := fw_load hb0 H.lp.1
  have hlen : (p :: todo).length < 2 ^ 64 := by have := H.stack.le; have := H.stack.lt; omega
  refine walk_exp hE hp head_walk hwf hin (by simp [headE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · have hc := hc.1
    dsimp only at hc
    rw [eval_zTest hl hlen] at hc
    simp at hc
  · have O := OkAt.of hm1 hS
    have hd : st1.data.dmem = st.data.dmem := leaf_same hwf O
    refine .done _ ⟨hpc1, x, th, rfl, H.inv.of_same P hd O.hm.df, ?_, ?_, hd ▸ H.fix, hd ▸ H.stack,
      (O.rv (.rax, _) (by simp)).trans hl, ?_⟩
    · rw [O.rsp, hb0]; rfl
    · rw [O.r14 rfl]; exact senv_base1
    · exact (O.rv (.r15, _) (by simp)).trans ((fw_load hb0 H.lp.2).trans (ofNat_toNat _))

/-- **The pop and the probe**: from the pop with the stack `p :: todo`, the hit at the bucket `find`
names, or the miss. -/
theorem pop_probe (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) {st : MachineState}
    (h : AtTop c k s (p :: todo) st) :
    Eventually c.E.tr (fun st' ↦ PopHit c k s p todo st' ∨ PopMiss c k s p todo st') st := by
  obtain ⟨hpc, x, th, rfl, H⟩ := h
  have hlen : todo.length + 1 ≤ th.cap.toNat := by have := H.stack.le; simpa using this
  have hcap : 4 * th.cap.toNat < 2 ^ 63 := H.stack.lt
  have hblk := H.stack.block (List.cons_ne_nil _ _)
  have hO := H.inv.offTmp P (r := (th.ptr, 4 * th.cap.toNat)) (by rw [hblk]; exact List.mem_singleton_self _)
  have hcellO : Off c.F c.sa st.data.dmem (th.ptr + BitVec.ofNat 64 (4 * todo.length)) 4 :=
    Off.sub hO (by show 4 * todo.length + 4 ≤ 4 * th.cap.toNat; omega) (by decide)
  let env := senv c.F c.sa c.vp st.data [(th.ptr + BitVec.ofNat 64 (4 * todo.length), 4)] [3]
  have hwf : env.WFRo := H.inv.wf1 P hcellO (absurd (List.mem_singleton_self 3))
  have hin : OIn c.E env := P.env_in (.read (List.mem_singleton_self 3) fun i hi ↦ (H.inv.tmpE P
    ⟨(th.ptr, 4 * th.cap.toNat), by rw [hblk]; exact List.mem_singleton_self _,
      inRange_of_off hO.2.1 (by show 4 * todo.length + 4 ≤ 4 * th.cap.toNat; omega) (Hints.inRange_off0 hi)⟩).1)
  have hb3 : env.base 3 = th.ptr + BitVec.ofNat 64 (4 * todo.length) := senv_base (r := 0) rfl
  have hm : Match env popS st.data := match_body ⟨rfl, trivial⟩ H.rsp H.r14 trivial ⟨by
      show popA.eval env = env.base 3 + BitVec.ofInt 64 0
      rw [popA, eval_mkAdd64, eval_mkAdd64, eval_mkBin, ofInt0, hb3]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      change reg st.data .r15 + reg st.data .rax * BitVec.ofNat 64 4 + BitVec.ofNat 64 (2 ^ 64 - 4) = _
      rw [H.rax, H.r15, List.length_cons, BitVec.add_assoc, popA_arith todo.length (by omega)],
        trivial⟩ trivial
  refine walk_exp hE hp pop_walk hwf hin (by simp [popE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have hb0 : env.base 0 = c.F := senv_base0
  have h0 : env.regions[0]? = some (c.F, frameBytes) := rfl
  have I1 := H.inv.leafF P hwf h0 rfl O rfl H.inv.df
  have hlen1 : lenM1.eval env = BitVec.ofNat 64 todo.length := by
    show BinOp.apply .add .W64 (reg st.data .rax) (BitVec.ofNat 64 18446744073709551615) = _
    rw [H.rax]
    simp only [BinOp.apply, low_W64, ext_W64, List.length_cons]
    rw [BitVec.ofNat_add, BitVec.add_assoc,
      show 1#64 + BitVec.ofNat 64 18446744073709551615 = 0#64 from by decide, BitVec.add_zero]
  have htl : todo.length < 2 ^ 64 := by omega
  have hrsp1 : rspOf st1.data = c.F + 8#64 := by rw [O.rsp, hb0]; rfl
  have h141 : reg st1.data .r14 = c.sa := by rw [O.r14 rfl]; exact senv_base1
  -- The cell `p`, its hash and `h2`.
  have hp32 : p < 2 ^ 32 := H.stack.cells p List.mem_cons_self
  have hkey : env.load 3 0 4 = BitVec.ofNat 64 p := load_eval (by
    rw [hb3, add0]
    have := H.stack.vec todo.length (by simp)
    rwa [reverse_cons_last] at this)
  have hrdx1 : (reg st1.data .rdx).toNat % 2 ^ 32 = p := by
    rw [O.rv (.rdx, keyS) (by simp), show keyS.eval env = env.load 3 0 4 from rfl, hkey,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p < 2 ^ 64), Nat.mod_eq_of_lt hp32]
  have hrcx1 : reg st1.data .rcx = BitVec.ofNat 64 (foldHash p) :=
    (O.rv (.rcx, hashS) (by simp)).trans (eval_hashS hkey hp32)
  have hrdi1 : reg st1.data .rdi = 0#64 := O.rv (.rdi, .lit 0) (by simp)
  have hw := link_words H.inv
  have hrax1 : reg st1.data .rax = x.h.x.linkCtrl := (O.rv (.rax, .load 1 152 8) (by simp)).trans
    (eval_load8 (by rw [senv_base1]; exact hw.1))
  have hrsi1 : reg st1.data .rsi = BitVec.ofNat 64 x.h.x.links.mask :=
    (O.rv (.rsi, .load 1 160 8) (by simp)).trans (load_eval (by rw [senv_base1]; exact hw.2))
  have hh2 := h2At_of_h2L hkey hp32 (O.vr (.mm0, h2L) (by simp))
  -- The stack without `p`.
  have hag : ∀ q, InRegions (th.block 4) q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq ↦ H.inv.leafF_blk P hwf h0 rfl O rfl hq
  have hstk : StackAt c th todo st1.data.dmem := by
    refine ⟨fw_keep O h0 (by decide) rfl H.stack.cap, fw_keep O h0 (by decide) rfl H.stack.ptr,
      by omega, hcap, fun i hi ↦ ?_, fun q hq ↦ H.stack.cells q (List.mem_cons_of_mem _ hq)⟩
    have hi' : i < todo.length := by simpa using hi
    have := H.stack.vec i (by simp; omega)
    rw [reverse_cons_lt p todo hi'] at this
    exact vec_word (n := todo.length + 1) (by omega) hlen hag this
  have hlp : LenPtr c th todo st1.data.dmem := by
    refine ⟨?_, ?_⟩
    · have := fw_put (o := 8) O h0 (by decide) (v := lenM1) rfl
      rwa [hlen1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt htl] at this
    · have := fw_put (o := 16) O h0 (by decide) (v := .reg .r15) rfl
      rwa [show (Sym.reg .r15).eval env = th.ptr from H.r15] at this
  have hA : Popped c x th todo p st1.data :=
    ⟨⟨I1, hrsp1, h141, H.fix.keep O h0 rfl, hstk, hlp⟩,
      I1.probeAt P hrsp1 h141 hrax1 hrsi1 hrdx1 hh2⟩
  refine (group_loop hE hp hA.probe (x.h.x.links.mask + 1) (foldHash p &&& x.h.x.links.mask) 0 st1 hpc1
    (Same.refl _) ?_ ?_ (hasEmpty_of_gen H.inv.held.full.linksGen (foldHash p))).monoR fun st2 h2 ↦ ?_
  · rw [hrcx1, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (ProverAsm.Model.Segments.RawTable.foldHash_lt p)]
  · rw [hrdi1]; rfl
  · rcases h2 with ⟨I, hI, hpc2, hs2, hr8, hr9⟩ | ⟨hI, hpc2, hs2, hr10⟩
    · exact .inl ⟨hpc2, x, th, I, rfl, hA.of_same P hs2, hI, hr8, hr9⟩
    · exact .inr ⟨hpc2, x, th, rfl, hA.of_same P hs2, hI, hr10⟩

/-- **The miss**: a pass with no cell at the free. -/
theorem miss_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) {st : MachineState}
    (h : PopMiss c k s p todo st) :
    Eventually c.E.tr (AtElem c k (s.clearLinks p) todo (s.seg.links p)) st := by
  obtain ⟨hpc, x, th, rfl, H, hf, hr10⟩ := h
  have hnil : x.s.seg.links p = [] := links_nil_of_find H.inv.held.full.seg.links hf
  have hself : x.s.clearLinks p = x.s := by
    have : ProverAsm.Model.Segments.setAt x.s.seg.links p [] = x.s.seg.links := by
      funext q; unfold ProverAsm.Model.Segments.setAt; split
      · subst_vars; exact hnil.symm
      · rfl
    unfold SegMem.clearLinks
    rw [this]
  rw [hnil, hself]
  let env := senv c.F c.sa c.vp st.data [] []
  have hwf : env.WFRo := H.inv.wf0 P
  have hin : OIn c.E env := P.env_in .nil
  have hm : Match env missS st.data :=
    match_body trivial H.rsp H.r14 ⟨hr10, trivial⟩ trivial trivial
  refine walk_exp hE hp miss_walk hwf hin (by simp [missE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have h0 : env.regions[0]? = some (c.F, frameBytes) := rfl
  have I1 := H.inv.leafF P hwf h0 rfl O rfl H.inv.df
  let mh : VecHdr := ⟨0#64, 4#64⟩
  have hmb : mh.block 4 = [] := VecHdr.block_of_eq rfl
  refine .done _ ⟨by simp only [↓reduceIte]; exact hpc1, x, th, mh, [], 0, rfl, rfl,
    ⟨by rw [hmb, List.append_nil]; exact I1, by rw [O.rsp, senv_base0]; rfl,
      by rw [O.r14 rfl]; exact senv_base1, H.fix.keep O h0 rfl,
      H.stack.keep (fun o n ho h ↦ ?_) fun q hq ↦ H.inv.leafF_blk P hwf h0 rfl O rfl hq,
      ⟨fw_keep O h0 (by decide) rfl H.lp.1, fw_keep O h0 (by decide) rfl H.lp.2⟩,
      fw_put (o := 32) O h0 (by decide) (v := .lit 4) rfl,
      fw_put (o := 80) O h0 (by decide) (v := .lit 0) rfl, Nat.zero_le _, by decide,
      fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun h ↦ absurd h (Nat.lt_irrefl _),
      fun h ↦ absurd h (Nat.lt_irrefl _), le_rfl⟩⟩
  rcases ho with rfl | rfl
  · exact fw_keep O h0 (by decide) rfl h
  · exact fw_keep O h0 (by decide) rfl h

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
