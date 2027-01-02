import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Steps
import ProverAsm.Heavy

/-!
# The entry's own code after `cpu::execute::execute`: the two drop glues and `Memory::word` (x86-64)

- `Const`: read-only bytes of the image that the steps leave alone;
- `Now.trace`: the call of `drop_glue::<Trace>` on the run's trace in the frame;
- `Now.program`: the call of `drop_glue::<Program>` on the program in the frame;
- `Now.word`: the call of `Memory::word`, its result in the frame.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.ProveExec.Sites
open ProverX64V3Clmul.Shim.Drop (not_mem_of_prefix notin_of_pfx Blk loadW wf_of_list apart_of_off)
open ProverX64V3Clmul.Shim.Drop.Trace (sl sl_in sl_len Runs CapOk DropCapPre caps_moved pos_of_mem_traceBlocks)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call entryFrame)
open ProverX64V3Clmul.Execute.Word (WordPre WordPost PageOk wordBytes pageOf entryOf cellOf unwrittenConst)
open ProverAsm.Contract.Layout (traceBlocks DropTracePost)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (ProgramRepr HeapBlock programBlocks)

/-- **The trace's drop with the hole left alone**, from `DropCapPre`. -/
theorem trace_hole [Host] {k S Sf : Nat} {rt : Runtime} (hp : Placed ProverX64V3Clmul.Execute.TraceTraceTrace2.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) (σ : RtState) :
    Spec (Kraken.label! ProverX64V3Clmul.Execute.TraceTraceTrace2.entryLabel) (DropCapPre rt S σ) (fun m m' ↦ DropTracePost rt S σ m m' ∧ HoleKept m m') := by
  intro m0 hpre
  have hC := Drop.Trace.facts2
  rw [show ProverX64V3Clmul.Execute.TraceTraceTrace2.entryLabel = Drop.Trace.code2.entry from rfl, hp.label hC.2.2.1]
  exact Eventually.bind (Drop.Trace.walk_spec hC hp hfree (by omega) (Drop.Trace.pre_of (by omega) hpre) (Drop.Trace.rowsOk_szM hpre)) fun st h ↦ by
    obtain ⟨hpc, hrsp, hpost⟩ := h.spec
    exact .done _ ⟨hpc, hrsp, Drop.Trace.post_of (by omega) hpre hpost, h.2.2.2⟩

section
variable [Host] {c : Call} {σ σ1 σ' : RtState} {m m1 m' : MachineData} {all d ds : List Blk} {X : BitVec 64 → Prop} {q : BitVec 64} {k i : Nat} {l : Label} {st cs : MachineState} {R : MachineState → Prop}

/-! ## Constants -/

/-- **Bytes that the steps leave alone**: data memory, not the runtime's, in no object and in no block. -/
structure Const (c : Call) (σ1 : RtState) (m1 : MachineData) (all : List Blk) (b : Blk) : Prop where
  mapped : Mapped m1.dmem b.1 b.2
  own : ∀ q, InRange b.1 b.2 q → ¬ σ1.own q
  obj : ∀ q, InRange b.1 b.2 q → ¬ Obj c q
  blk : ∀ q, InRange b.1 b.2 q → ¬ InBlocks all q

theorem Now.const (N : Now c σ1 m1 all X d σ m) (S : Start c σ1 m1 all X) {b : Blk} (C : Const c σ1 m1 all b) (hq : InRange b.1 b.2 q) : m.dmem.get? q = m1.dmem.get? q ∧ ¬ σ.own q := by
  have h1 : (m1.dmem.get? q).isSome := by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hq
    exact C.mapped i hi
  have h2 := C.own q hq
  have h3 : ¬ InBlocks d q := fun ⟨b', hb, h⟩ ↦ C.blk q hq ⟨b', N.pfx.subset hb, h⟩
  refine ⟨N.get h1 h2 (fun h ↦ C.obj q hq (wr_obj S.legal S.io h)) h3, fun h ↦ ?_⟩
  rcases N.eff.2.2.2.2.1 q h with h | h | h
  · exact h2 h
  · exact not_isNone_of_isSome h1 h
  · exact h3 h

/-! ## The callee's stack -/

theorem Edge.low_iff (e : Edge k i l m cs) (P : Pt c σ m) (hc : c.Legal) : scratchRet cs.data c.S q ↔ Low c q := by
  have h := rsp_facts hc
  have hb := base_toNat hc
  have hS : c.S = c.n - 976 := rfl
  have h1 : (rspOf cs.data).toNat = (rspOf c.m).toNat - 976 := by
    rw [e.rsp, P.rsp]
    exact (toNat_sub_of_le (S := 8) (by omega)).trans (by omega)
  rw [scratchRet_iff (by omega) (by omega), ExecuteExit.low_iff hc]
  omega

/-- A byte off the callee's stack is as it was at the call. -/
theorem Edge.eq (e : Edge k i l m cs) (P : Pt c σ m) (hc : c.Legal) (h : ¬ Low c q) : cs.data.dmem.get? q = m.dmem.get? q := by
  refine e.same q fun hq ↦ h ?_
  have h0 := rsp_facts hc
  have hb := base_toNat hc
  rw [P.rsp, inRange_num (toNat_sub_of_le (S := 8) (by omega)) (by omega)] at hq
  rw [ExecuteExit.low_iff hc]
  omega

theorem obj_low (hc : c.Legal) (h : Low c q) : Obj c q := .inl (by
  have h0 := rsp_facts hc
  rw [low_iff hc] at h
  rw [stk_iff hc]
  omega)

theorem frm_low (hc : c.Legal) {o : Nat} (ho : o < 976) : ¬ Low c (c.base + BitVec.ofNat 64 o) := by
  have h0 := rsp_facts hc
  rw [low_iff hc, frm_toNat hc (by omega) (.inl ho)]
  omega

/-- The entry's stack does not wrap around. -/
theorem low_wrap (e : Edge k i l m cs) (P : Pt c σ m) (hc : c.Legal) : NoWrap (rspOf cs.data - BitVec.ofNat 64 c.S) (c.S + 8) := by
  have h := rsp_facts hc
  have hb := base_toNat hc
  have hS : c.S = c.n - 976 := rfl
  have h1 : (rspOf cs.data).toNat = (rspOf c.m).toNat - 976 := by
    rw [e.rsp, P.rsp]
    exact (toNat_sub_of_le (S := 8) (by omega)).trans (by omega)
  unfold NoWrap
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)]
  omega

/-- A part of the frame does not wrap around. -/
theorem frm_wrap (hc : c.Legal) {o n : Nat} (h : o + n ≤ 976) (hn : 0 < n) : NoWrap (c.base + BitVec.ofNat 64 o) n := by
  have h0 := rsp_facts hc
  unfold NoWrap
  rw [frm_toNat hc (by omega) (.inl (by omega))]
  omega

/-- A range whose bytes are off the callee's stack. -/
theorem off_stack (e : Edge k i l m cs) (P : Pt c σ m) (hc : c.Legal) {a : BitVec 64} {n : Nat} (hw : NoWrap a n) (hn : 0 < n) (h : ∀ i < n, ¬ Low c (a + BitVec.ofNat 64 i)) : ProverAsm.Statement.Commit.X64.OffStack cs.data c.S a n :=
  ⟨hw, apart_of_off hw (low_wrap e P hc) hn (by omega) fun i hi hq ↦ h i hi ((Edge.low_iff e P hc).1 hq)⟩

/-- A byte of the frame is in no GOT slot. -/
theorem frm_got (hc : c.Legal) {o n : Nat} (h : o + n ≤ 976) : GotApart (c.base + BitVec.ofNat 64 o) n := fun l hl i hi hq ↦ by
  obtain ⟨j, hj, e⟩ := ProverAsm.Runtime.range_exists hq
  refine obj_got hc (.inl (frm_obj hc (o := o + j) (by omega))) l hl i hi ?_
  rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## The trace -/

/-- **`drop_glue::<Trace>`** on the trace at the frame's byte 416. -/
theorem Now.trace (N : Now c σ1 m1 all X d σ st.data) (S : Start c σ1 m1 all X) {kt : Nat} (hpT : Placed ProverX64V3Clmul.Execute.TraceTraceTrace2.code kt) (hp : Placed ec k)
    (hok : callOk ec i (init [8] [(.rsp, .ptr 0 8)]) ProverX64V3Clmul.Execute.TraceTraceTrace2.entryLabel = true) (hpc : st.pc = Host.addrOf (k + i)) (hdi : reg st.data .rdi = c.base + BitVec.ofNat 64 416)
    (hX : ∀ o < 976, 416 ≤ o → ¬ X (c.base + BitVec.ofNat 64 o)) (hcap : CapOk m1.dmem (c.base + BitVec.ofNat 64 416)) (hpf : d ++ traceBlocks m1.dmem (c.base + BitVec.ofNat 64 416) <+: all)
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + i + 1) → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Now c σ1 m1 all X (d ++ traceBlocks m1.dmem (c.base + BitVec.ofNat 64 416)) σ' st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have h0 := rsp_facts hc
  have hS : c.S = c.n - 976 := rfl
  have hlib := contracts_up hc.contracts.1 (Nat.le_refl _)
  have hpre := N.pt.rtPre hc
  refine .step _ _ (N.direct S hp hok hpc) fun cs e ↦ ?_
  have hrdi : reg cs.data .rdi = c.base + BitVec.ofNat 64 416 := (e.args .rdi (by simp)).trans hdi
  set T := c.base + BitVec.ofNat 64 416 with hT
  have hsub : ∀ b ∈ traceBlocks m1.dmem T, b ∈ all ∧ b ∉ d := fun b hb ↦ ⟨hpf.subset (List.mem_append_right _ hb), notin_of_pfx hpf S.nodup hb⟩
  have frmT : ∀ j < 224, T + BitVec.ofNat 64 j = c.base + BitVec.ofNat 64 (416 + j) := fun j _ ↦ by rw [hT, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hbl : ∀ q, InRegions (traceBlocks m1.dmem T) q → cs.data.dmem.get? q = m1.dmem.get? q := fun q ⟨b, hb, hq⟩ ↦ by
    obtain ⟨h1, h2⟩ := hsub b hb
    rw [Edge.eq e N.pt hc fun h ↦ S.off b h1 q hq (obj_low hc h)]
    exact N.blk S h1 h2 hq
  obtain ⟨hTc, hbs⟩ := caps_moved (T' := T) hcap (fun j hj ↦ by
    rw [frmT j hj, Edge.eq e N.pt hc (frm_low hc (by omega))]
    exact N.frm S (by omega) (hX _ (by omega) (by omega))) hbl
  have hrt := e.rtPre hpre
  have hlv : ∀ b ∈ traceBlocks m1.dmem T, b ∈ σ.live := fun b hb ↦ N.mem S (hsub b hb).1 (hsub b hb).2
  have hDC : DropCapPre c.rt c.S σ cs.data := by
    unfold DropCapPre
    rw [hrdi, hbs]
    refine ⟨hrt, .of_push (N.pt.align hc) e.rsp (e.df.trans N.pt.df), hTc, fun j hj ↦ ?_, ⟨fun r hr ↦ ?_, .cons (fun r hr ↦ ?_) ?_⟩, fun b hb ↦ ⟨hlv b hb, (hrt.2.2.1.2.2 b (hlv b hb)).1, (hrt.2.2.1.2.2 b (hlv b hb)).2.1⟩⟩
    · rw [frmT j hj]
      exact e.kept _ (N.pt.obj _ (.inl (frm_obj hc (by omega)))).1
    · rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨off_stack e N.pt hc (frm_wrap hc (o := 416) (n := 224) (by omega) (by omega)) (by omega) fun j hj ↦ ?_, fun j hj ↦ ?_, frm_got hc (n := 224) (by omega)⟩
        · show ¬ Low c (T + _)
          rw [frmT j hj]
          exact frm_low hc (by omega)
        · show ¬ σ.own (T + BitVec.ofNat 64 j)
          rw [frmT j hj]
          exact (N.pt.obj _ (.inl (frm_obj hc (by omega)))).2
      · refine ⟨off_stack e N.pt hc (hrt.2.2.1.2.2 r (hlv r hr)).2.1 (pos_of_mem_traceBlocks hr) fun j hj h ↦ S.off r (hsub r hr).1 _ (ProverAsm.Runtime.inRange_add hj) (obj_low hc h), fun j hj ↦ ?_, fun l hl j hj h ↦ ?_⟩
        · exact hrt.2.2.1.1 r (hlv r hr) j hj
        · exact hrt.2.2.2.2.1.2.1 r (hlv r hr) l hl j hj h
    · exact (apart_of_off (hrt.2.2.1.2.2 r (hlv r hr)).2.1 (frm_wrap hc (o := 416) (n := 224) (by omega) (by omega)) (pos_of_mem_traceBlocks hr) (by omega) fun j hj h ↦
        S.off r (hsub r hr).1 _ (ProverAsm.Runtime.inRange_add hj) (.inl (by
          obtain ⟨j', hj', e'⟩ := ProverAsm.Runtime.range_exists h
          rw [e', frmT j' hj']
          exact frm_obj hc (by omega)))).symm
    · have hn : (traceBlocks m1.dmem T).Nodup := (List.nodup_append.mp (hpf.sublist.nodup S.nodup)).2.1
      exact hn.imp_of_mem fun {a b} ha hb hne ↦ apart_of_pairwise hrt.2.2.1.2.1 (hlv a ha) (hlv b hb) hne
  refine Eventually.bind (e.ret_of (trace_hole hpT hlib.2.2.2.2.2.2.2.2.1 (by omega) σ) hDC) fun st' ⟨h1, h2, ⟨σ', hpost, hlive, hdf⟩, hh⟩ ↦ ?_
  rw [hrdi, hbs] at hpost hlive
  refine cont st' σ' h1 (fun r hr ↦ (hpost.regs r hr).trans (e.saved r (by cases r <;> simp_all [calleeSaved]))) (N.call S e hpf h2 hdf hpost hlive hh)

/-! ## The program -/

/-- **`drop_glue::<Program>`** on the program at the frame's byte 704. -/
theorem Now.program (N : Now c σ1 m1 all X d σ st.data) (S : Start c σ1 m1 all X) {kd kh : Nat} (hpD : Placed ProverX64V3Clmul.Isa.ProgramProgramProgram.code kd) (hpH : Placed ProverX64V3Clmul.Isa.IsaRHintHashMap.code kh) (hp : Placed ec k)
    (hok : callOk ec i (init [8] [(.rsp, .ptr 0 8)]) ProverX64V3Clmul.Isa.ProgramProgramProgram.entryLabel = true) (hpc : st.pc = Host.addrOf (k + i)) (hdi : reg st.data .rdi = c.base + BitVec.ofNat 64 704)
    (hX : ∀ o < 976, 416 ≤ o → ¬ X (c.base + BitVec.ofNat 64 o)) {PR : ProgramRepr} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (hP : PR.programAt m1.dmem (c.base + BitVec.ofNat 64 704) p bl)
    (hjt : HintsJtAt m1.dmem) (hjc : Const c σ1 m1 all ((Kraken.label! hintsJtLabel).toBitVec, 64)) (hjg : GotApart (Kraken.label! hintsJtLabel).toBitVec 64) (hpf : d ++ bl <+: all)
    (cont : ∀ st' σ', st'.pc = Host.addrOf (k + i + 1) → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → Now c σ1 m1 all X (d ++ bl) σ' st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have h0 := rsp_facts hc
  have hS : c.S = c.n - 976 := rfl
  have hlib := contracts_up hc.contracts.1 (Nat.le_refl _)
  have hpre := N.pt.rtPre hc
  refine .step _ _ (N.direct S hp hok hpc) fun cs e ↦ ?_
  have hrdi : reg cs.data .rdi = c.base + BitVec.ofNat 64 704 := (e.args .rdi (by simp)).trans hdi
  set T := c.base + BitVec.ofNat 64 704 with hT
  have hsub : ∀ b ∈ bl, b ∈ all ∧ b ∉ d := fun b hb ↦ ⟨hpf.subset (List.mem_append_right _ hb), notin_of_pfx hpf S.nodup hb⟩
  have frmT : ∀ j < 216, T + BitVec.ofNat 64 j = c.base + BitVec.ofNat 64 (704 + j) := fun j _ ↦ by rw [hT, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hP' : PR.programAt cs.data.dmem T p bl := ProverAsm.Model.End.ProgramRepr.programAt_copy hP (fun j hj ↦ by
    rw [frmT j hj, Edge.eq e N.pt hc (frm_low hc (by omega))]
    exact N.frm S (by omega) (hX _ (by omega) (by omega))) fun b hb j hj ↦ by
      obtain ⟨h1, h2⟩ := hsub b hb
      have hq := ProverAsm.Runtime.inRange_add (a := b.1) hj
      rw [Edge.eq e N.pt hc fun h ↦ S.off b h1 _ hq (obj_low hc h)]
      exact N.blk S h1 h2 hq
  obtain ⟨-, hokP, hbl⟩ := hP'
  have jt : ∀ j < 64, InRange (Kraken.label! hintsJtLabel).toBitVec 64 ((Kraken.label! hintsJtLabel).toBitVec + BitVec.ofNat 64 j) := fun j hj ↦ ProverAsm.Runtime.inRange_add hj
  have hjt' : HintsJtAt cs.data.dmem := Drop.Prog.jtAt_congr hjt fun j hj ↦ by
    rw [Edge.eq e N.pt hc fun h ↦ hjc.obj _ (jt j hj) (obj_low hc h)]
    exact (N.const S hjc (jt j hj)).1
  have hrt := e.rtPre hpre
  have hlv : ∀ b ∈ bl, b ∈ σ.live := fun b hb ↦ N.mem S (hsub b hb).1 (hsub b hb).2
  have hn : bl.Nodup := (List.nodup_append.mp (hpf.sublist.nodup S.nodup)).2.1
  have hS80 : c.S - 80 + Drop.Prog.pF.P + 8 = c.S := by show c.S - 80 + 72 + 8 = c.S; omega
  have hwT : NoWrap T 216 := frm_wrap hc (by omega) (by omega)
  have V : Drop.Pre Drop.Prog.pF c.rt (c.S - 80) σ (Drop.Prog.objs T) (programBlocks cs.data.dmem T) cs.data := by
    rw [← hbl]
    refine ⟨⟨by decide, by decide⟩, by rw [hS80]; exact hrt, .of_push (N.pt.align hc) e.rsp (e.df.trans N.pt.df), fun o ho ↦ ?_, .cons (fun o ho ↦ ?_) (List.pairwise_singleton _ _), hlv, hn, fun b hb j hj ↦ ?_⟩
    · rw [hS80]
      simp only [Drop.Prog.objs, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · refine ⟨fun j hj ↦ ?_, hwT, fun j hj ↦ ?_, frm_got hc (n := 216) (by omega)⟩ <;> show _ <;> dsimp only at hj ⊢ <;> rw [frmT j hj]
        · exact e.kept _ (N.pt.obj _ (.inl (frm_obj hc (by omega)))).1
        · exact ⟨(N.pt.obj _ (.inl (frm_obj hc (by omega)))).2, fun h ↦ frm_low hc (o := 704 + j) (by omega) ((Edge.low_iff e N.pt hc).1 h)⟩
      · exact ⟨hjt'.1, hjt'.2.1, fun j hj ↦ ⟨(N.const S hjc (jt j hj)).2, fun h ↦ hjc.obj _ (jt j hj) (obj_low hc ((Edge.low_iff e N.pt hc).1 h))⟩, hjg⟩
    · rw [List.mem_singleton] at ho
      subst ho
      refine (apart_of_off hjt.2.1 hwT (by decide) (by decide) fun j hj h ↦ hjc.obj _ (jt j hj) (.inl ?_)).symm
      obtain ⟨j', hj', e'⟩ := ProverAsm.Runtime.range_exists h
      rw [e', frmT j' hj']
      exact frm_obj hc (by omega)
    · rw [hS80]
      have hq := ProverAsm.Runtime.inRange_add (a := b.1) hj
      have ho := S.off b (hsub b hb).1 _ hq
      refine ⟨fun h ↦ ho (obj_low hc ((Edge.low_iff e N.pt hc).1 h)), fun o ho' ↦ ?_⟩
      simp only [Drop.Prog.objs, List.mem_cons, List.not_mem_nil, or_false] at ho'
      rcases ho' with rfl | rfl
      · intro h
        obtain ⟨j', hj', e'⟩ := ProverAsm.Runtime.range_exists h
        refine ho (.inl ?_)
        rw [e', frmT j' hj']
        exact frm_obj hc (by omega)
      · exact fun h ↦ hjc.blk _ h ⟨b, (hsub b hb).1, hq⟩
  refine Eventually.bind (e.ret_of (Drop.Prog.prog_spec hpD hpH hlib.2.2.2.2.2.2.2.2.1 (by omega) T σ) ⟨V, hrdi, hokP, hjt'⟩) fun st' ⟨h1, h2, ⟨σ', hpost, hlive, hdf⟩, hh⟩ ↦ ?_
  rw [hS80] at hpost
  rw [← hbl] at hpost hlive
  exact cont st' σ' h1 (fun r hr ↦ (hpost.regs r hr).trans (e.saved r (by cases r <;> simp_all [calleeSaved]))) (N.call S e hpf h2 hdf hpost hlive hh)

/-! ## `Memory::word` -/

/-- The call at 288 leaves RCX alone. -/
def rcxOk : Bool :=
  match (ec[288]? : Option Directive) with
  | some (.instr (.regular .W64 _ op)) =>
    match stepOp op (init [8] [(.rsp, .ptr 0 8)]) with
    | some (S', _) => decide (S'.reg .rcx = some (.reg .rcx))
    | _ => false
  | _ => false

/-- **The call of `Memory::word`**, with RCX. -/
theorem Now.wordEdge (N : Now c σ1 m1 all X d σ st.data) (S : Start c σ1 m1 all X) (hp : Placed ec k) (hpc : st.pc = Host.addrOf (k + 288)) :
    step1 Host.exe st (fun cs ↦ Edge k 288 ProverX64V3Clmul.Execute.MemoryWord.entryLabel st.data cs ∧ cs.data.regs.get64 .rcx = st.data.regs.get64 .rcx) := by
  have hi : ∃ i, ec[288]? = some (.instr i) := by
    cases h : ec[288]? with
    | none => exact absurd (show rcxOk = true by decide +kernel) (by unfold rcxOk; rw [h]; simp)
    | some d => cases d with
      | instr i => exact ⟨i, rfl⟩
      | _ => exact absurd (show rcxOk = true by decide +kernel) (by unfold rcxOk; rw [h]; simp)
  obtain ⟨i, hi⟩ := hi
  refine StepRel.lift (hpc ▸ instr_off (hp.1.getElem?_of hi rfl)) ?_
  refine step1_and (N.direct S hp (by decide +kernel) hpc) ?_
  have hok : rcxOk = true := by decide +kernel
  obtain ⟨m, pc⟩ := st
  subst hpc
  have hs := (N.pt.rtPre S.legal).1
  unfold rcxOk at hok
  split at hok
  · rename_i w op hi
    split at hok
    · rename_i S' x hx
      have hdp : [Kraken.Directive.instr (.regular .W64 w op)].IsInfixAt Host.prog (k + 288) :=
        List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
          obtain rfl : j = 0 := by simpa using hj
          exact hp.1.getElem?_of hi rfl
      have hwf : (Env.ofMachine m [(rspOf m - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + 288 + 1)).toBitVec).WF := wf_of_list (fun x hx ↦ by
        rw [List.mem_singleton] at hx
        subst hx
        exact ⟨slot_mapped hs, slot_noWrap hs⟩) (List.pairwise_singleton _ _)
      have hm0 : Match (Env.ofMachine m [(rspOf m - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + 288 + 1)).toBitVec) (init [8] [(.rsp, .ptr 0 8)]) m :=
        match_ofMachine (regions := [(rspOf m - 8#64, 8)]) ⟨rfl, trivial⟩ ⟨slot_rsp, trivial⟩ trivial trivial trivial
      refine step1_mono (stepOp_step1 hdp hwf.toWFRo hm0 hx fun _ _ ↦ rfl) fun st ⟨hm', _⟩ ↦ ?_
      exact hm'.regs _ _ (by simpa using hok)
    · cases hok
  · cases hok

/-- **What `Memory::word` reads at the call `m`**, if the memory has the cell's page `pg`. -/
structure CellOk (c : Call) (pg : BitVec 64) (m : MachineData) : Prop where
  entry : ProverAsm.Runtime.WordAt m.dmem (entryOf m) 8 pg.toNat
  entryWrap : NoWrap (entryOf m) 8
  ne : pg ≠ 0
  cell : Mapped m.dmem (cellOf pg m) 24
  cellWrap : NoWrap (cellOf pg m) 24
  entryOff : ∀ i < 8, ¬ Obj c (entryOf m + BitVec.ofNat 64 i)
  cellOff : ∀ i < 24, ¬ Obj c (cellOf pg m + BitVec.ofNat 64 i)

/-- **A call of `Memory::word`** with its result at the frame's byte 64. -/
theorem Now.word (N : Now c σ1 m1 all X d σ st.data) (S : Start c σ1 m1 all X) {kw : Nat} (hpW : Placed ProverX64V3Clmul.Execute.MemoryWord.code kw) (hp : Placed ec k) (hpc : st.pc = Host.addrOf (k + 288))
    (hdi : reg st.data .rdi = c.base + BitVec.ofNat 64 64) (hX : ∀ q, InRange (c.base + BitVec.ofNat 64 64) 24 q → X q) (hz : BytesAt m1.dmem (addrOf unwrittenConst) (List.replicate 24 0)) (hzw : NoWrap (addrOf unwrittenConst) 24) (hzc : Const c σ1 m1 all (addrOf unwrittenConst, 24))
    {pg : BitVec 64} (hpg : pageOf st.data < (reg st.data .rdx).toNat → CellOk c pg st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 289) → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → Now c σ1 m1 all X d σ st'.data →
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ Low c q ∨ InRange (c.base + BitVec.ofNat 64 64) 24 q) → BytesAt st'.data.dmem (c.base + BitVec.ofNat 64 64) (wordBytes pg st.data) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hc := S.legal
  have h0 := rsp_facts hc
  have hpre := N.pt.rtPre hc
  refine .step _ _ (N.wordEdge S hp hpc) fun cs ⟨e, hcx⟩ ↦ ?_
  have hrdi : reg cs.data .rdi = c.base + BitVec.ofNat 64 64 := (e.args .rdi (by simp)).trans hdi
  have hrsi : reg cs.data .rsi = reg st.data .rsi := e.args .rsi (by simp)
  have hrdx : reg cs.data .rdx = reg st.data .rdx := e.args .rdx (by simp)
  have hrcx : reg cs.data .rcx = reg st.data .rcx := hcx
  have e1 : pageOf cs.data = pageOf st.data := by unfold pageOf; rw [hrcx]
  have e2 : entryOf cs.data = entryOf st.data := by unfold entryOf; rw [hrsi, e1]
  have e3 : cellOf pg cs.data = cellOf pg st.data := by unfold cellOf; rw [hrcx]
  have same : ∀ q, ¬ Obj c q → cs.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ Edge.eq e N.pt hc fun h ↦ hq (obj_low hc h)
  have hwD : NoWrap (c.base + BitVec.ofNat 64 64) 24 := frm_wrap hc (by omega) (by omega)
  have inD : ∀ q, InRange (c.base + BitVec.ofNat 64 64) 24 q → Obj c q := fun q h ↦ by
    obtain ⟨j, hj, rfl⟩ := ProverAsm.Runtime.range_exists h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact .inl (frm_obj hc (by omega))
  have hzr : ∀ j < 24, InRange (addrOf unwrittenConst) 24 (addrOf unwrittenConst + BitVec.ofNat 64 j) := fun j hj ↦ ProverAsm.Runtime.inRange_add hj
  have hs0 : StackOk cs.data 0 := StackOk.mono (e.stack hpre.1) (Nat.zero_le _)
  have hW : WordPre pg cs.data := by
    refine ⟨hs0, fun j hj ↦ ?_, by rw [hrdi]; exact hwD, ?_, fun j hj ↦ ?_, hzw, ?_, fun h ↦ ?_⟩
    · rw [hrdi, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact e.kept _ (N.pt.obj _ (.inl (frm_obj hc (by omega)))).1
    · rw [hrdi, e.rsp]
      refine apart_of_off hwD (slot_noWrap hpre.1) (by decide) (by decide) fun j hj h ↦ ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      have hb := base_toNat hc
      rw [N.pt.rsp, inRange_num (KeccakGkr.toNat_sub_of_le (S := 8) (by omega)) (by omega), frm_toNat hc (by omega) (.inl (by omega))] at h
      omega
    · have hj' : j < 24 := by simpa using hj
      rw [same _ (hzc.obj _ (hzr j hj')), (N.const S hzc (hzr j hj')).1]
      exact hz j hj
    · rw [hrdi]
      exact apart_of_off hzw hwD (by decide) (by decide) fun j hj h ↦ hzc.obj _ (hzr j hj) (inD _ h)
    · rw [e1, hrdx] at h
      have P := hpg h
      refine ⟨?_, by rw [e2]; exact P.entryWrap, P.ne, fun j hj ↦ ?_, by rw [e3]; exact P.cellWrap, ?_, ?_⟩
      · rw [e2]
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · rw [same _ (P.entryOff j hj)]
          exact P.entry.1 j hj
        · rw [← P.entry.2]
          exact wordOf_congr fun j hj ↦ same _ (P.entryOff j hj)
      · rw [e3, same _ (P.cellOff j hj)]
        exact P.cell j hj
      · rw [e2, hrdi]
        exact apart_of_off P.entryWrap hwD (by decide) (by decide) fun j hj h ↦ P.entryOff j hj (inD _ h)
      · rw [e3, hrdi]
        exact apart_of_off P.cellWrap hwD (by decide) (by decide) fun j hj h ↦ P.cellOff j hj (inD _ h)
  refine Eventually.bind (e.ret_of (word_df hpW pg) hW) fun st' ⟨h1, h2, ⟨hb, hsm, hsv⟩, hdf⟩ ↦ ?_
  rw [hrdi] at hb hsm
  have hw : wordBytes pg cs.data = wordBytes pg st.data := by
    unfold wordBytes
    rw [e1, hrdx, e3]
    split
    · rename_i h
      exact bytesOf_congr fun j hj ↦ same _ ((hpg h).cellOff j hj)
    · rfl
  rw [hw] at hb
  have hsame : SameOutside st.data.dmem st'.data.dmem (fun q ↦ Low c q ∨ InRange (c.base + BitVec.ofNat 64 64) 24 q) := fun q hq ↦ by
    rw [hsm q fun h ↦ hq (.inr h)]
    exact Edge.eq e N.pt hc fun h ↦ hq (.inl h)
  exact cont st' h1 (fun r hr ↦ (hsv.1 r hr).trans (e.saved r (by cases r <;> simp_all [calleeSaved]))) (N.write S h2 (hdf.trans e.df) (fun q hq ↦ hsv.2 q (e.kept q hq)) (hsame.mono fun q h ↦ h.imp_right (hX q))) hsame hb

end

#guard_axioms trace_hole
#guard_axioms Now.trace
#guard_axioms Now.program
#guard_axioms Now.word

end ProverX64V3Clmul.Shim.ExecuteExit
