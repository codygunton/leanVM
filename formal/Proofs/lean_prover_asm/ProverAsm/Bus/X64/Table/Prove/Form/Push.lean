module

public import ProverAsm.Bus.X64.Table.Prove.Form.Split
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Bus.X64.Table.Prove.Form.GroupWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.GroupWalks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The groups of a form (340 to 282 or 635)

`groups_part`: from `GroupStart` or `NoEdges` to `GroupsDone`: the groups are the model's. `push_turn` (359 to 375): the group is written and the counts are freed.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Form

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Statement.RawVec (coreReserveSym eventGrowOneSym)
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor GrowFits)
open LeanVM.Parameters

set_option Elab.async false
set_option linter.unusedSectionVars false


@[expose] public section

/-- **The groups are built**: at 282 if the form has a linear term, at 635 if not. -/
structure GroupsDone [Host] (X : Ctx) (σ' : RtState) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop where
  pc : (st.pc = Host.addrOf (X.k + 282) ∧ linOf X.t.coeffs ≠ []) ∨ (st.pc = Host.addrOf (X.k + 635) ∧ linOf X.t.coeffs = [])
  bld : Bld X σ' (grpBlocks v e gv rv) st
  lin : LinHeld X v st.data
  hdr : HdrAt X st.data 1536 e
  groups : GroupsAt X gv rv gs st.data
  all : gs = groupLoop X.n (edgesOf X.t.prods).length (edgesOf X.t.prods)
  few : gs.length < 2 ^ 32
  r14 : reg st.data .r14 = BitVec.ofNat 64 (linOf X.t.coeffs).length
  r13 : reg st.data .r13 = gv.ptr
  r12 : reg st.data .r12 = BitVec.ofNat 64 gs.length

end

section
variable [Host] {X : Ctx} {σ' : RtState} {st : MachineState} {v e gv rb : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {es : List (Nat × Nat × E)} {Sm Sr : Nat} {p : BitVec 64}

variable (G : Good X)
include G

/-- **The group is pushed, the counts are freed** (359 to 378, 282 or 635). -/
theorem push_turn (F : Callees X Sm Sr) (C : PushCut X σ' p v e gv rv gs es (argmaxLast (degrees es) X.n) rb st) :
    Goes X (fun st' ↦ (∃ σ' gv rv gs es', es'.length < es.length ∧ TurnCut X σ' v e gv rv gs es' st') ∨ ∃ σ' gv rv gs, GroupsDone X σ' v e gv rv gs st') st := by
  obtain ⟨hpc, S, hroom, h576, h256, h12, h14, h15, hbx⟩ := C
  have hL := S.left
  have hstep := groupLoop_step S.some hL.cols
  have hshort := length_filter_not_lt (countP_meets_pos S.some hL.cols)
  have hf : argmaxLast (degrees es) X.n < X.n := (lastMax_argmaxLast (degrees es) G.sizes.2.1).1
  have hn := G.sizes.2.2.1
  have hlin := (linOf_length X.t.coeffs).trans_lt hn
  generalize argmaxLast (degrees es) X.n = f at *
  have hshort : (othersOf f es).length < es.length := hshort
  have hel := hL.small
  have hfew := hL.few
  have hk := S.grp.bld.kept G
  have hg := S.grp.groups
  have hzl : (gs.zip rv).length = gs.length := by rw [List.length_zip, hg.same]; omega
  have gm : (gv.ptr, 32 * gv.cap.toNat) ∈ gv.block 32 := by rw [block_pos (by omega)]; exact List.mem_singleton_self _
  have eo : [(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 = ([(p, 8 * X.n)] ++ rb.block 32 ++ v.block 32 ++ e.block 40) ++ gv.block 32 ++ (rv.flatMap (·.block 32) ++ X.rest) := by simp only [grpBlocks, Ctx.rest, List.append_assoc]
  have hgo : (gv.ptr, 32 * gv.cap.toNat) ∈ [(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := by rw [eo]; exact List.mem_append_left _ (List.mem_append_right _ gm)
  have hng := not_mid hk eo gm
  have sub1 : ∀ b ∈ ([(p, 8 * X.n)] ++ rb.block 32 ++ v.block 32 ++ e.block 40) ++ (rv.flatMap (·.block 32) ++ X.rest), b ∈ [(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := fun b h ↦ by rw [eo]; exact others_sub b h
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hap : Apart (off gv.ptr (32 * gs.length)) 32 (gotAddr "free") 8 := by
    have h : Apart gv.ptr (32 * gv.cap.toNat) (gotAddr "free") 8 := by
      have := got_own hk hsy hgo
      unfold Apart at this ⊢; simp only at this; omega
    have h2 := apart_sub (a := 32 * gs.length) (k := 32) (a' := 0) (k' := 8) h (own_live hk hgo).2.1 (got_seen G.H hk hsy).noWrap (by omega) (by decide) (by decide) (by decide)
    rwa [off_zero] at h2
  refine form_walk (A := pushT) (vs := [off gv.ptr (32 * gs.length), gotAddr "free", gv.ptr, BitVec.ofNat 64 gs.length, rb.cap, rb.ptr, BitVec.ofNat 64 (termsOf f es).length, BitVec.ofNat 64 f, p, BitVec.ofNat 64 (othersOf f es).length, BitVec.ofNat 64 X.n])
    (rs := [(off gv.ptr (32 * gs.length), 32), (gotAddr "free", 8)]) (bs := []) G hk S.grp.bld.body.rbp wPush1 rfl ⟨win_seen G hk hgo (by simp only; omega) (by decide), got_seen G.H hk hsy, trivial⟩ ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩ hpc rfl
    ⟨h12, h14, h15, hbx, trivial⟩ ⟨frame_in G.H rfl (.of hg.hdr.2 rfl), frame_in G.H rfl (.ofNat S.w480), frame_in G.H rfl (.of h576 rfl), frame_in G.H rfl (.ofNat h256), frame_in G.H rfl (.of S.w192 rfl), ?_, trivial⟩ ⟨rfl, trivial⟩
    ⟨by ev; rw [num_shl]; exact off_congr (by omega), trivial⟩ (fun _ h ↦ by cases h) rfl rfl ⟨rfl, trivial⟩ S.grp.bld.reach
    ⟨⟨0, [(1168, 1176)], depth X.c.m0 + 8, by omega, .inr ⟨1, 0, 32, (gv.ptr, 32 * gv.cap.toNat), 32 * gs.length, 32, by decide +kernel, hgo, rfl, by simp only; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩, trivial⟩
  · show ByteWord st.data.dmem (gotAddr "free" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "free").toBitVec
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label hk hsy
  obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.r13, .var 21), (.r12, .bin .add .W64 (.var 22) (.lit 1)), (.rdi, .var 27), (.r15, .var 28), (.rbx, .var 29)]) (by decide +kernel)
  obtain ⟨w1, -⟩ := leaf_fws G.H rfl hl (l := [(1168, .bin .add .W64 (.var 22) (.lit 1))]) (by decide +kernel)
  obtain ⟨u0, u1, u2, u3, -⟩ := leaf_words hl (r := 1) (l := [(0, .var 26), (8, .var 23), (16, .var 24), (24, .var 25)]) (by decide +kernel) (b := off gv.ptr (32 * gs.length)) (n := 32) rfl
  ev at r2 w1 u0 u1 u2 u3
  have s1 := s1 _ sub1 hng
  rw [← BitVec.ofNat_add] at r2
  rw [← BitVec.ofNat_add, ofNat_word (by omega)] at w1
  have b1 : Buf st1.data.dmem gv 4 grpR ((gs ++ [(f, termsOf f es)]).zip (rv ++ [rb])) := by
    rw [List.zip_append hg.same.symm]
    refine hg.buf.push (by omega) (fun i hi hx ↦ q1 i hi (by omega)) fun i hi ↦ ?_
    interval_cases i
    exacts [at_place u0 (by omega), at_place u1 (by omega), at_place u2 (by omega), at_place u3 (by omega)]
  -- The blocks without the counts.
  refine free_step G.H F.free F.libc k1 (b := (p, 8 * X.n)) (.head _) hl.2.2.1 r3 hr1 fun st2 σ2 k2 a2 ↦ ?_
  have hpm : (rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1).Perm ([] ++ grpBlocks v e gv (rv ++ [rb]) ++ X.P.tabs ++ X.pv.block 1) := List.perm_iff_count.mpr fun a ↦ by
    simp only [grpBlocks, List.nil_append, List.count_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega
  have hnd : ((p, 8 * X.n) :: (rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1)).Nodup := own_nodup hk
  obtain ⟨hnp, hnd⟩ := List.nodup_cons.mp hnd
  have hin : ∀ b ∈ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1, b ∈ ([(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1).filter (· ∉ [(p, 8 * X.n)]) := fun b h ↦
    List.mem_filter.mpr ⟨List.mem_cons_of_mem _ h, decide_eq_true fun x ↦ hnp (List.mem_singleton.mp x ▸ h)⟩
  have k2' : KeptC X.c (depth X.c.m0) σ2 X.lines ([] ++ grpBlocks v e gv (rv ++ [rb]) ++ X.P.tabs ++ X.pv.block 1) st2.data := k2.sub (fun b h ↦ hin b (hpm.mem_iff.mpr h)) (hpm.nodup_iff.mp hnd)
  have s2a : Stay X.c [] (rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) st1.data st2.data := (Stay.after a2).sub hin
  have al : ∀ b, b ∈ rb.block 32 ∨ b ∈ v.block 32 ∨ b ∈ e.block 40 ∨ b ∈ rv.flatMap (·.block 32) ∨ b ∈ X.rest → b ∈ rb.block 32 ++ (v.block 32 ++ (e.block 40 ++ (rv.flatMap (·.block 32) ++ X.rest))) := fun b h ↦ by simp only [List.mem_append] at h ⊢; tauto
  have al1 : ∀ b ∈ rb.block 32 ++ (v.block 32 ++ (e.block 40 ++ (rv.flatMap (·.block 32) ++ X.rest))), b ∈ ([(p, 8 * X.n)] ++ rb.block 32 ++ v.block 32 ++ e.block 40) ++ (rv.flatMap (·.block 32) ++ X.rest) := fun b h ↦ by simp only [List.mem_append] at h ⊢; tauto
  have al2 : ∀ b ∈ rb.block 32 ++ (v.block 32 ++ (e.block 40 ++ (rv.flatMap (·.block 32) ++ X.rest))), b ∈ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := fun b h ↦ by simp only [grpBlocks, Ctx.rest, List.mem_append] at h ⊢; tauto
  have s2 := (s1.sub al1).trans (s2a.sub al2) fun _ h ↦ h
  have w := fun {o u : Nat} (ho : o ∈ [160, 1120, 1312, 152, 1152, 1160]) (h : FW X.c st.data o u) ↦ s2.word (os := [160, 1120, 1312, 152, 1152, 1160]) (by decide +kernel) ho h
  have hgs : GroupsAt X gv (rv ++ [rb]) (gs ++ [(f, termsOf f es)]) st2.data := by
    refine ⟨⟨w (by decide) hg.hdr.1, w (by decide) hg.hdr.2⟩, by rw [List.length_append]; exact s2a.word (os := [1168]) rfl (.head _) w1, by rw [List.length_append, List.length_append, hg.same]; rfl,
      b1.same fun b h ↦ s2a.blocks.same (by simp only [grpBlocks, List.mem_append]; tauto) le_rfl, fun i hi ↦ ?_⟩
    rw [List.length_append, List.length_singleton] at hi
    by_cases h : i < gs.length
    · have h2 : i < rv.length := by rw [hg.same]; exact h
      have := hg.rights i h
      rw [List.getElem_append_left h, List.getD_eq_getElem?_getD, List.getElem?_append_left h2, ← List.getD_eq_getElem?_getD]
      refine this.same fun b hx ↦ s2.blocks.same (al b (.inr (.inr (.inr (.inl (List.mem_flatMap.mpr ⟨rv.getD i default, ?_, hx⟩)))))) le_rfl
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      exact List.getElem_mem h2
    · obtain rfl : i = gs.length := by omega
      rw [List.getElem_append_right le_rfl, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hg.same])]
      simp only [hg.same, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, List.getElem_cons_zero]
      exact S.rbuf.same fun b hx ↦ s2.blocks.same (al b (.inl hx)) le_rfl
  have g2 : Grp X [] σ2 v e gv (rv ++ [rb]) (gs ++ [(f, termsOf f es)]) st2 := ⟨S.grp.bld.step G s2 k2' (fun b h ↦ al b (by tauto)) a2.reach, S.grp.lin.stay s2 (fun b h ↦ al b (by tauto)), S.grp.hdr.stay s2, hgs, w (by decide) S.grp.n1, w (by decide) S.grp.n2, w (by decide) S.grp.n8.1, w (by decide) S.grp.n8.2⟩
  have hb2 : Buf st2.data.dmem e 5 edgeR (othersOf f es) := S.buf.same fun b h ↦ s2.blocks.same (al b (by tauto)) le_rfl
  have hL2 : Left X (gs ++ [(f, termsOf f es)]) (othersOf f es) := ⟨by rw [← hL.all, hstep, List.append_assoc]; rfl, fun x hx ↦ hL.cols x (List.mem_filter.mp hx).1, by rw [List.length_append, List.length_singleton]; omega⟩
  refine form_walk (A := grpEndT) (vs := [0, BitVec.ofNat 64 (othersOf f es).length, BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 (gs.length + 1), BitVec.ofNat 64 X.n]) (rs := []) (bs := []) G k2' (s2.rbp.trans S.grp.bld.body.rbp) wGrpEnd rfl trivial trivial
    (a2.pc.trans hl.2.2.2) rfl ⟨(a2.regs .r15 rfl).trans r4, (a2.regs .r13 rfl).trans r1, (a2.regs .r12 rfl).trans r2, (a2.regs .rbx rfl).trans r5, trivial⟩ ⟨frame_in G.H rfl (.ofNat g2.lin.len), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl
    ⟨trivial, trivial, trivial, trivial⟩ a2.reach
    ⟨⟨8, [(1552, 1560)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, ⟨8, [(1552, 1560)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨z1, z2, z3, z4, z5, -⟩ := leaf_regs hl3 (l := [(.r14, .var 21), (.r13, .var 22), (.r12, .var 23), (.rbx, .var 24), (.r15, .var 20)]) (by decide +kernel)
    have g3 := g2.step G (tmp' := []) s3 k3 grp_sub hr3
  · obtain ⟨c1, c2, -⟩ := hl3.2.1
    ev at c1 c2
    have h0 : othersOf f es = [] := List.length_eq_zero_iff.mp ((num_eq (by omega) (by decide)).mp c2)
    have ha := hL2.all
    rw [h0, show groupLoop X.n ([] : List (Nat × Nat × E)).length [] = [] from rfl, List.append_nil] at ha
    exact .done _ (.inl (.inr ⟨_, _, _, _, .inl ⟨hl3.2.2, fun h ↦ c1 (by rw [h]; rfl)⟩, g3.bld, g3.lin, g3.hdr, g3.groups, ha, hL2.small.2, z1, z2, by rw [List.length_append]; exact z3⟩))
  · obtain ⟨c1, c2, -⟩ := hl3.2.1
    ev at c1 c2
    have h0 : othersOf f es = [] := List.length_eq_zero_iff.mp ((num_eq (by omega) (by decide)).mp c2)
    have ha := hL2.all
    rw [h0, show groupLoop X.n ([] : List (Nat × Nat × E)).length [] = [] from rfl, List.append_nil] at ha
    exact .done _ (.inl (.inr ⟨_, _, _, _, .inr ⟨hl3.2.2, List.length_eq_zero_iff.mp ((num_eq (by omega) (by decide)).mp c1)⟩, g3.bld, g3.lin, g3.hdr, g3.groups, ha, hL2.small.2, z1, z2, by rw [List.length_append]; exact z3⟩))
  · obtain ⟨c1, -⟩ := hl3.2.1
    ev at c1
    exact .done _ (.inl (.inl ⟨_, _, _, _, _, hshort, hl3.2.2, g3, hL2, fun h ↦ c1 (by rw [show othersOf f es = [] from h]; rfl), hb2.same fun b h ↦ s3.blocks.same (edge_sub b h) le_rfl, z5, z4, by rw [List.length_append]; exact z3⟩))

/-- **All groups** (340 to 282 or 635). -/
public theorem groups_part (F : Callees X Sm Sr) (h8 : EightOk X) (C : GroupStart X σ' v e st) : Goes X (fun st' ↦ ∃ σ' gv rv gs, GroupsDone X σ' v e gv rv gs st') st := by
  refine (group_start_turn G C).bind fun st1 C1 ↦ ?_
  refine loop_down (Inv := fun n st ↦ ∃ σ' gv rv gs es, n = es.length ∧ TurnCut X σ' v e gv rv gs es st) (fun n st ⟨σ', gv, rv, gs, es, hn, C⟩ ↦ ?_) _ st1 ⟨_, _, _, _, _, rfl, C1⟩
  subst hn
  refine (count_part G F C).bind fun _ hx ↦ ?_
  rcases hx with ⟨_, _, C2⟩ | hx
  swap
  · exact .done _ (.inr (.inr hx))
  refine (best_part G h8 C2).bind fun _ C3 ↦ (split_part G F C3).bind fun _ hx ↦ ?_
  rcases hx with ⟨_, _, _, C4⟩ | hx
  swap
  · exact .done _ (.inr (.inr hx))
  refine (push_turn G F C4).mono fun _ hx ↦ ?_
  rcases hx with (⟨σ2, gv2, rv2, gs2, es2, hlt, C5⟩ | hx) | hx
  · exact .inl ⟨_, hlt, σ2, gv2, rv2, gs2, es2, rfl, C5⟩
  · exact .inr (.inl hx)
  · exact .inr (.inr hx)

#guard_axioms groups_part

end

end ProverAsm.Bus.X64.Table.Prove.Form
