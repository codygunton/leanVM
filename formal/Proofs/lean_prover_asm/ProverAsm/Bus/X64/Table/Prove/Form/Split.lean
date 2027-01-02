module

public import ProverAsm.Bus.X64.Table.Prove.Form.Best
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Bus.X64.Table.Prove.Form.GroupWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.GroupWalks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A turn of the groups: the edges are split (505 to 621)

`split_part`: from `Found` to `PushCut` (359), where the edges of the left factor are the terms of the right one, in the buffer `rb`, and the others are at the head of the edges' buffer. The list in memory is `rest k ++ es.drop (rest k).length`.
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

/-- The terms of the right factor of the column `f`. -/
abbrev termsOf (f : Nat) (es : List (Nat × Nat × E)) : Lin := (es.filter (meets f)).map fun x ↦ (partner f x, x.2.2)

/-- The edges that do not meet the column `f`. -/
abbrev othersOf (f : Nat) (es : List (Nat × Nat × E)) : List (Nat × Nat × E) := es.filter fun x ↦ !meets f x

/-- **While the edges are split**: `l` is the list in the edges' buffer, `r` the terms so far, in the buffer `rb`; `f` is the left factor. -/
structure Sp [Host] (X : Ctx) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es l : List (Nat × Nat × E)) (f : Nat) (rb : VecHdr) (r : Lin) (st : MachineState) : Prop where
  grp : Grp X ([(p, 8 * X.n)] ++ rb.block 32) σ' v e gv rv gs st
  left : Left X gs es
  some : es ≠ []
  buf : Buf st.data.dmem e 5 edgeR l
  hdr : HdrAt X st.data 704 rb
  rbuf : Buf st.data.dmem rb 4 linR r
  w192 : FW X.c st.data 192 p.toNat
  w224 : FW X.c st.data 224 e.ptr.toNat
  w384 : FW X.c st.data 384 es.length
  w480 : FW X.c st.data 480 f

/-- **The group is pushed next** (359): there is a place for it. -/
structure PushCut [Host] (X : Ctx) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (f : Nat) (rb : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 359)
  sp : Sp X σ' p v e gv rv gs es (othersOf f es) f rb (termsOf f es) st
  room : gs.length < gv.cap.toNat
  w576 : FW X.c st.data 576 rb.ptr.toNat
  w256 : FW X.c st.data 256 (termsOf f es).length
  r12 : reg st.data .r12 = BitVec.ofNat 64 gs.length
  r14 : reg st.data .r14 = rb.cap
  r15 : reg st.data .r15 = BitVec.ofNat 64 (othersOf f es).length
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.n

end

/-- **The search for the first edge of the column**, at edge `k` (514). -/
structure HitCut [Host] (X : Ctx) (k : Nat) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 514)
  sp : Sp X σ' p v e gv rv gs es es f ⟨0, 8⟩ [] st
  lt : k < es.length
  w32 : FW X.c st.data 32 gs.length
  miss : ∀ i (h : i < es.length), i < k → meets f es[i] = false
  r14 : reg st.data .r14 = off e.ptr (40 * k)
  r13 : reg st.data .r13 = off e.ptr (40 * (k + 1))
  r15 : reg st.data .r15 = BitVec.ofNat 64 k

/-- **After the first edge of the column**, at edge `k` (577). -/
structure SplitCut [Host] (X : Ctx) (k : Nat) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (f : Nat) (rb : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 577)
  sp : Sp X σ' p v e gv rv gs es (othersOf f (es.take k) ++ es.drop (othersOf f (es.take k)).length) f rb (termsOf f (es.take k)) st
  lt : k < es.length
  gap : (othersOf f (es.take k)).length < k
  w256 : FW X.c st.data 256 (termsOf f (es.take k)).length
  w576 : FW X.c st.data 576 rb.ptr.toNat
  r13 : reg st.data .r13 = off e.ptr (40 * k)
  r14 : reg st.data .r14 = BitVec.ofNat 64 k
  r15 : reg st.data .r15 = BitVec.ofNat 64 (othersOf f (es.take k)).length
  rbx : reg st.data .rbx = tf X.c.m0 704

/-- **The edges are split** (621). -/
structure SplitEnd [Host] (X : Ctx) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (f : Nat) (rb : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 621)
  sp : Sp X σ' p v e gv rv gs es (othersOf f es) f rb (termsOf f es) st
  w256 : FW X.c st.data 256 (termsOf f es).length
  r15 : reg st.data .r15 = BitVec.ofNat 64 (othersOf f es).length

/-- **All edges are looked at**: the code asks for a place for the group at directive `i`. -/
structure RoomCut [Host] (X : Ctx) (i : Nat) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (f : Nat) (rb : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + i)
  sp : Sp X σ' p v e gv rv gs es (othersOf f es) f rb (termsOf f es) st
  w576 : FW X.c st.data 576 rb.ptr.toNat
  w256 : FW X.c st.data 256 (termsOf f es).length
  r12 : reg st.data .r12 = BitVec.ofNat 64 gs.length
  r14 : reg st.data .r14 = rb.cap
  r15 : reg st.data .r15 = BitVec.ofNat 64 (othersOf f es).length
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.n

/-- **A term has a place** (560): edge `k` meets the column. -/
structure TermCut [Host] (X : Ctx) (k : Nat) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (f : Nat) (rb : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 560)
  sp : Sp X σ' p v e gv rv gs es (othersOf f (es.take k) ++ es.drop (othersOf f (es.take k)).length) f rb (termsOf f (es.take k)) st
  lt : k < es.length
  gap : (othersOf f (es.take k)).length < k
  mine : meets f es[k] = true
  room : (termsOf f (es.take k)).length < rb.cap.toNat
  w576 : FW X.c st.data 576 rb.ptr.toNat
  r12 : reg st.data .r12 = BitVec.ofNat 64 (partner f es[k])
  rsi : reg st.data .rsi = BitVec.ofNat 64 (termsOf f (es.take k)).length
  r13 : reg st.data .r13 = off e.ptr (40 * k)
  r14 : reg st.data .r14 = BitVec.ofNat 64 k
  r15 : reg st.data .r15 = BitVec.ofNat 64 (othersOf f (es.take k)).length
  rbx : reg st.data .rbx = tf X.c.m0 704

section
variable [Host] {X : Ctx} {σ' σ'' : RtState} {st st' : MachineState} {v e gv rb : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {es l : List (Nat × Nat × E)} {r : Lin} {k f Sm Sr : Nat} {L : List (Nat × Nat)} {p : BitVec 64} {bs : List (BitVec 64 × Nat)}

omit [Host] in
theorem others_succ (hk : k < es.length) : othersOf f (es.take (k + 1)) = othersOf f (es.take k) ++ if meets f es[k] = false then [es[k]] else [] := by
  have := filter_take_succ es (fun x ↦ !meets f x) hk
  simpa using this

omit [Host] in
theorem terms_succ (hk : k < es.length) : termsOf f (es.take (k + 1)) = termsOf f (es.take k) ++ if meets f es[k] = true then [(partner f es[k], es[k].2.2)] else [] := by
  unfold termsOf
  rw [filter_take_succ es (meets f) hk, List.map_append]
  by_cases h : meets f es[k] = true <;> simp [h]

omit [Host] in
theorem terms_le : (termsOf f (es.take k)).length ≤ k := by
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)

/-- **The split's state across a step**: what is in the two buffers is given. -/
theorem Sp.step {rb' : VecHdr} {r' : Lin} {l' : List (Nat × Nat × E)} (G : Good X) (S : Sp X σ' p v e gv rv gs es l f rb r st) (s : Stay X.c L bs st.data st'.data)
    (hk : KeptC X.c (depth X.c.m0) σ'' X.lines ([(p, 8 * X.n)] ++ rb'.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) st'.data) (hb : ∀ b ∈ v.block 32 ++ (gv.block 32 ++ rv.flatMap (·.block 32)) ++ X.rest, b ∈ bs) (hr : Reaches X.s0 st')
    (h1 : Buf st'.data.dmem e 5 edgeR l') (h2 : HdrAt X st'.data 704 rb') (h3 : Buf st'.data.dmem rb' 4 linR r') (c1 : clearAll L baseOs = true := by decide +kernel) (c2 : clearAll L grpOs = true := by decide +kernel)
    (c3 : clearAll L [192, 224, 384, 480] = true := by decide +kernel) : Sp X σ'' p v e gv rv gs es l' f rb' r' st' :=
  ⟨S.grp.step G s hk hb hr c1 c2, S.left, S.some, h1, h2, h3, s.word c3 (by decide) S.w192, s.word c3 (by decide) S.w224, s.word c3 (by decide) S.w384, s.word c3 (by decide) S.w480⟩

omit [Host] in
theorem rb_sub : ∀ b ∈ rb.block 32, b ∈ [(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := fun b h ↦ by
  simp only [List.mem_append]; tauto

section
variable (G : Good X)
include G

/-- A step that writes the frame alone. -/
theorem Sp.quiet (S : Sp X σ' p v e gv rv gs es l f rb r st) (s : Stay X.c L ([(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) st.data st'.data)
    (hk : KeptC X.c (depth X.c.m0) σ' X.lines ([(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) st'.data) (hr : Reaches X.s0 st') (c1 : clearAll L baseOs = true := by decide +kernel) (c2 : clearAll L grpOs = true := by decide +kernel)
    (c3 : clearAll L [192, 224, 384, 480] = true := by decide +kernel) (c4 : clearAll L [704, 712] = true := by decide +kernel) : Sp X σ' p v e gv rv gs es l f rb r st' :=
  S.step G s hk grp_sub hr (S.buf.same fun b h ↦ s.blocks.same (edge_sub b h) le_rfl) ⟨s.word c4 (by decide) S.hdr.1, s.word c4 (by decide) S.hdr.2⟩ (S.rbuf.same fun b h ↦ s.blocks.same (rb_sub b h) le_rfl) c1 c2 c3

/-- **The left factor is stored** (505). -/
theorem split0_turn (C : Found X σ' p v e gv rv gs es st) : Eventually (step1 Host.exe) (HitCut X 0 σ' p v e gv rv gs es (argmaxLast (degrees es) X.n)) st := by
  obtain ⟨hpc, T, h8⟩ := C
  have hk := T.grp.bld.kept G
  have hf : argmaxLast (degrees es) X.n < 2 ^ 64 := by
    have h1 := (lastMax_argmaxLast (degrees es) G.sizes.2.1).1
    have := G.sizes.2.2.1
    omega
  refine form_walk (A := split0T) (vs := [0, BitVec.ofNat 64 (argmaxLast (degrees es) X.n), e.ptr]) (rs := []) (bs := []) G hk T.grp.bld.body.rbp wSplit0 rfl trivial trivial hpc rfl ⟨h8, trivial⟩ ⟨frame_in G.H rfl (.of T.e224 rfl), trivial⟩ trivial trivial
    (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial⟩ T.grp.bld.reach ⟨⟨8, [(480, 488), (704, 728)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  obtain ⟨r1, r2, r3, -⟩ := leaf_regs hl (l := [(.r14, .var 21), (.r13, .bin .add .W64 (.var 21) (.lit 40)), (.r15, .lit 0)]) (by decide +kernel)
  obtain ⟨w1, w2, w3, -⟩ := leaf_fws G.H rfl hl (l := [(480, .var 20), (704, .lit 0), (712, .lit 8)]) (by decide +kernel)
  ev at r1 r2 w1
  rw [ofNat_word hf] at w1
  have T1 : Grp X ([(p, 8 * X.n)] ++ (⟨0, 8⟩ : VecHdr).block 32) σ' v e gv rv gs st1 := T.grp.step G s1 k1 grp_sub hr1
  exact .done _ ⟨hl.2.2, ⟨T1, T.left, T.some, T.buf.same fun b h ↦ s1.blocks.same (edge_sub b h) le_rfl, ⟨w2, w3⟩, .nil rfl rfl, s1.word (os := [192]) (by decide +kernel) (.head _) T.cnt.ptr, s1.word (os := [224]) (by decide +kernel) (.head _) T.e224,
    s1.word (os := [384]) (by decide +kernel) (.head _) T.e384, w1⟩, List.length_pos_iff.mpr T.some, s1.word (os := [32]) (by decide +kernel) (.head _) T.e32, fun _ _ h ↦ absurd h (Nat.not_lt_zero _), r1.trans off_zero.symm, r2, r3⟩

omit [Host] G in
public theorem event_sub : (((callsIn tableCode 0 tableCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains eventGrowOneSym = true := by
  set_option maxRecDepth 100000 in decide +kernel


/-- **A place for the group** (617 to 359). -/
theorem room0_turn (F : Callees X Sm Sr) (C : RoomCut X 617 σ' p v e gv rv gs es f rb st) : Goes X (fun st' ↦ ∃ σ' gv, PushCut X σ' p v e gv rv gs es f rb st') st := by
  obtain ⟨hpc, S, h576, h256, h12, h14, h15, hbx⟩ := C
  have hk := S.grp.bld.kept G
  have hg := S.grp.groups
  have hzl : (gs.zip rv).length = gs.length := by rw [List.length_zip, hg.same]; omega
  have hle := hg.buf.le
  have hgl := S.left.small.2
  rw [hzl] at hle
  refine form_walk (A := room0T) (vs := [0, rb.cap, BitVec.ofNat 64 gs.length, gv.cap, BitVec.ofNat 64 (othersOf f es).length, BitVec.ofNat 64 X.n]) (rs := []) (bs := []) G hk S.grp.bld.body.rbp wRoom0 rfl trivial trivial hpc rfl ⟨h14, h12, h15, hbx, trivial⟩
    ⟨frame_in G.H rfl (.of hg.hdr.1 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, rfl, trivial⟩ S.grp.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.r14, .var 20), (.r12, .var 21), (.r15, .var 23), (.rbx, .var 24)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
  · refine .done _ (.inl ⟨σ', gv, hl.2.2, S.quiet G s1 k1 hr1, Nat.lt_of_le_of_ne hle fun x ↦ c1 (by rw [x, BitVec.ofNat_toNat, BitVec.setWidth_eq]), s1.word (os := [576]) rfl (.head _) h576, s1.word (os := [256]) rfl (.head _) h256, r2, r1, r3, r4⟩)
  · have d5 := tmpl_reg hl (show wRoom0.S1.reg .rdi = some (.ptr 0 1160) by decide +kernel)
    have hfull : gs.length = gv.cap.toNat := by rw [← c1, ofNat_word (by omega)]
    have eo : ∀ gv : VecHdr, [(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 = ([(p, 8 * X.n)] ++ rb.block 32 ++ v.block 32 ++ e.block 40) ++ gv.block 32 ++ (rv.flatMap (·.block 32) ++ X.rest) := fun gv ↦ by
      simp only [grpBlocks, Ctx.rest, List.append_assoc]
    have E1 := hg.stay s1 (fun b h ↦ grp_sub b (List.mem_append_left _ (List.mem_append_right _ h))) rfl
    refine grow_step (o := 1152) (v := gv) G.H F.event F.rest (by rw [← eo]; exact k1) hl.2.2.1 (d5.trans (frame_ptr G.H rfl 1152)) (by decide) E1.hdr.1 E1.hdr.2 (by unfold GrowFits; omega) hr1
      (fun st2 hr2 hab ↦ .inr (refused_sub event_sub hr1 hl.2.2.1 hr2 hab)) fun st2 σ2 gv2 k2 a2 x1 x2 x3 x4 x5 x6 ↦ ?_
    have sub : ∀ b ∈ ([(p, 8 * X.n)] ++ rb.block 32 ++ v.block 32 ++ e.block 40) ++ (rv.flatMap (·.block 32) ++ X.rest), b ∈ [(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := fun b h ↦ by rw [eo]; exact others_sub b h
    have s2 := s1.trans (Stay.after a2) sub
    have hpos2 : 0 < gv2.cap.toNat := by omega
    have b2 : Buf st2.data.dmem gv2 4 grpR (gs.zip rv) := E1.buf.grown (by omega) (by omega) x4 (ptr_ne (s := 32) k2 hpos2 fun b hx ↦ List.mem_append_left _ (List.mem_append_right _ hx)) x5 x6
    rw [← eo] at k2
    have al : ∀ b, b ∈ [(p, 8 * X.n)] ++ rb.block 32 ∨ b ∈ v.block 32 ∨ b ∈ e.block 40 ∨ b ∈ rv.flatMap (·.block 32) ∨ b ∈ X.rest → b ∈ ([(p, 8 * X.n)] ++ rb.block 32 ++ v.block 32 ++ e.block 40) ++ (rv.flatMap (·.block 32) ++ X.rest) := fun b h ↦ by
      simp only [List.mem_append] at h ⊢; tauto
    have w := fun {o u : Nat} (ho : o ∈ [1168, 160, 1120, 1312, 152, 192, 224, 384, 480, 704, 712, 576, 256]) (h : FW X.c st.data o u) ↦ s2.word (os := [1168, 160, 1120, 1312, 152, 192, 224, 384, 480, 704, 712, 576, 256]) (by decide +kernel) ho h
    have g2 : Grp X ([(p, 8 * X.n)] ++ rb.block 32) σ2 v e gv2 rv gs st2 := by
      refine ⟨S.grp.bld.step G s2 k2 (fun b h ↦ al b (by simp only [h, or_true])) a2.reach, S.grp.lin.stay s2 (fun b h ↦ al b (.inr (.inl h))), S.grp.hdr.stay s2, ⟨⟨x1, x2⟩, w (by decide) hg.len, hg.same, b2, fun i hi ↦ (hg.rights i hi).same fun b hx ↦
        s2.blocks.same (al b (.inr (.inr (.inr (.inl (List.mem_flatMap.mpr ⟨rv.getD i default, ?_, hx⟩)))))) le_rfl⟩, w (by decide) S.grp.n1, w (by decide) S.grp.n2, w (by decide) S.grp.n8.1, w (by decide) S.grp.n8.2⟩
      have : i < rv.length := by rw [hg.same]; exact hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
      exact List.getElem_mem this
    exact .done _ (.inl ⟨σ2, gv2, a2.pc.trans hl.2.2.2, ⟨g2, S.left, S.some, S.buf.same fun b h ↦ s2.blocks.same (al b (.inr (.inr (.inl h)))) le_rfl, ⟨w (by decide) S.hdr.1, w (by decide) S.hdr.2⟩,
      S.rbuf.same fun b h ↦ s2.blocks.same (al b (.inl (List.mem_append_right _ h))) le_rfl, w (by decide) S.w192, w (by decide) S.w224, w (by decide) S.w384, w (by decide) S.w480⟩, by omega, w (by decide) h576, w (by decide) h256,
      (a2.regs .r12 rfl).trans r2, (a2.regs .r14 rfl).trans r1, (a2.regs .r15 rfl).trans r3, (a2.regs .rbx rfl).trans r4⟩)

/-- **A place for the group** (627 to 359). -/
theorem room_turn (F : Callees X Sm Sr) (C : RoomCut X 627 σ' p v e gv rv gs es f rb st) : Goes X (fun st' ↦ ∃ σ' gv, PushCut X σ' p v e gv rv gs es f rb st') st := by
  obtain ⟨hpc, S, h576, h256, h12, h14, h15, hbx⟩ := C
  have hk := S.grp.bld.kept G
  have hg := S.grp.groups
  have hzl : (gs.zip rv).length = gs.length := by rw [List.length_zip, hg.same]; omega
  have hle := hg.buf.le
  have hgl := S.left.small.2
  rw [hzl] at hle
  refine form_walk (A := roomT) (vs := [0, rb.cap, BitVec.ofNat 64 gs.length, gv.cap, BitVec.ofNat 64 (othersOf f es).length, BitVec.ofNat 64 X.n]) (rs := []) (bs := []) G hk S.grp.bld.body.rbp wRoom rfl trivial trivial hpc rfl ⟨h14, h12, h15, hbx, trivial⟩
    ⟨frame_in G.H rfl (.of hg.hdr.1 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, rfl, trivial⟩ S.grp.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.r14, .var 20), (.r12, .var 21), (.r15, .var 23), (.rbx, .var 24)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
  · refine .done _ (.inl ⟨σ', gv, hl.2.2, S.quiet G s1 k1 hr1, Nat.lt_of_le_of_ne hle fun x ↦ c1 (by rw [x, BitVec.ofNat_toNat, BitVec.setWidth_eq]), s1.word (os := [576]) rfl (.head _) h576, s1.word (os := [256]) rfl (.head _) h256, r2, r1, r3, r4⟩)
  · have d5 := tmpl_reg hl (show wRoom.S1.reg .rdi = some (.ptr 0 1160) by decide +kernel)
    have hfull : gs.length = gv.cap.toNat := by rw [← c1, ofNat_word (by omega)]
    have eo : ∀ gv : VecHdr, [(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 = ([(p, 8 * X.n)] ++ rb.block 32 ++ v.block 32 ++ e.block 40) ++ gv.block 32 ++ (rv.flatMap (·.block 32) ++ X.rest) := fun gv ↦ by
      simp only [grpBlocks, Ctx.rest, List.append_assoc]
    have E1 := hg.stay s1 (fun b h ↦ grp_sub b (List.mem_append_left _ (List.mem_append_right _ h))) rfl
    refine grow_step (o := 1152) (v := gv) G.H F.event F.rest (by rw [← eo]; exact k1) hl.2.2.1 (d5.trans (frame_ptr G.H rfl 1152)) (by decide) E1.hdr.1 E1.hdr.2 (by unfold GrowFits; omega) hr1
      (fun st2 hr2 hab ↦ .inr (refused_sub event_sub hr1 hl.2.2.1 hr2 hab)) fun st2 σ2 gv2 k2 a2 x1 x2 x3 x4 x5 x6 ↦ ?_
    have sub : ∀ b ∈ ([(p, 8 * X.n)] ++ rb.block 32 ++ v.block 32 ++ e.block 40) ++ (rv.flatMap (·.block 32) ++ X.rest), b ∈ [(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := fun b h ↦ by rw [eo]; exact others_sub b h
    have s2 := s1.trans (Stay.after a2) sub
    have hpos2 : 0 < gv2.cap.toNat := by omega
    have b2 : Buf st2.data.dmem gv2 4 grpR (gs.zip rv) := E1.buf.grown (by omega) (by omega) x4 (ptr_ne (s := 32) k2 hpos2 fun b hx ↦ List.mem_append_left _ (List.mem_append_right _ hx)) x5 x6
    rw [← eo] at k2
    have al : ∀ b, b ∈ [(p, 8 * X.n)] ++ rb.block 32 ∨ b ∈ v.block 32 ∨ b ∈ e.block 40 ∨ b ∈ rv.flatMap (·.block 32) ∨ b ∈ X.rest → b ∈ ([(p, 8 * X.n)] ++ rb.block 32 ++ v.block 32 ++ e.block 40) ++ (rv.flatMap (·.block 32) ++ X.rest) := fun b h ↦ by
      simp only [List.mem_append] at h ⊢; tauto
    have w := fun {o u : Nat} (ho : o ∈ [1168, 160, 1120, 1312, 152, 192, 224, 384, 480, 704, 712, 576, 256]) (h : FW X.c st.data o u) ↦ s2.word (os := [1168, 160, 1120, 1312, 152, 192, 224, 384, 480, 704, 712, 576, 256]) (by decide +kernel) ho h
    have g2 : Grp X ([(p, 8 * X.n)] ++ rb.block 32) σ2 v e gv2 rv gs st2 := by
      refine ⟨S.grp.bld.step G s2 k2 (fun b h ↦ al b (by simp only [h, or_true])) a2.reach, S.grp.lin.stay s2 (fun b h ↦ al b (.inr (.inl h))), S.grp.hdr.stay s2, ⟨⟨x1, x2⟩, w (by decide) hg.len, hg.same, b2, fun i hi ↦ (hg.rights i hi).same fun b hx ↦
        s2.blocks.same (al b (.inr (.inr (.inr (.inl (List.mem_flatMap.mpr ⟨rv.getD i default, ?_, hx⟩)))))) le_rfl⟩, w (by decide) S.grp.n1, w (by decide) S.grp.n2, w (by decide) S.grp.n8.1, w (by decide) S.grp.n8.2⟩
      have : i < rv.length := by rw [hg.same]; exact hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
      exact List.getElem_mem this
    exact .done _ (.inl ⟨σ2, gv2, a2.pc.trans hl.2.2.2, ⟨g2, S.left, S.some, S.buf.same fun b h ↦ s2.blocks.same (al b (.inr (.inr (.inl h)))) le_rfl, ⟨w (by decide) S.hdr.1, w (by decide) S.hdr.2⟩,
      S.rbuf.same fun b h ↦ s2.blocks.same (al b (.inl (List.mem_append_right _ h))) le_rfl, w (by decide) S.w192, w (by decide) S.w224, w (by decide) S.w384, w (by decide) S.w480⟩, by omega, w (by decide) h576, w (by decide) h256,
      (a2.regs .r12 rfl).trans r2, (a2.regs .r14 rfl).trans r1, (a2.regs .r15 rfl).trans r3, (a2.regs .rbx rfl).trans r4⟩)

/-- **All edges are split** (621). -/
theorem end_turn (F : Callees X Sm Sr) (C : SplitEnd X σ' p v e gv rv gs es f rb st) : Goes X (fun st' ↦ ∃ σ' gv, PushCut X σ' p v e gv rv gs es f rb st') st := by
  obtain ⟨hpc, S, h256, h15⟩ := C
  have hk := S.grp.bld.kept G
  have hg := S.grp.groups
  refine form_walk (A := splitEndT) (vs := [0, rb.ptr, rb.cap, BitVec.ofNat 64 gs.length, BitVec.ofNat 64 X.n, BitVec.ofNat 64 (othersOf f es).length, gv.cap]) (rs := []) (bs := []) G hk S.grp.bld.body.rbp wSplitEnd rfl trivial trivial hpc rfl ⟨h15, trivial⟩
    ⟨frame_in G.H rfl (.of S.hdr.2 rfl), frame_in G.H rfl (.of S.hdr.1 rfl), frame_in G.H rfl (.ofNat hg.len), frame_in G.H rfl (.ofNat S.grp.bld.base.cols), frame_in G.H rfl (.of hg.hdr.1 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial⟩ S.grp.bld.reach
    ⟨⟨8, [(576, 584)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.r12, .var 22), (.r14, .var 21), (.r15, .var 24), (.rbx, .var 23)]) (by decide +kernel)
  obtain ⟨w1, -⟩ := leaf_fws G.H rfl hl (l := [(576, .var 20)]) (by decide +kernel)
  exact room_turn G F ⟨hl.2.2, S.quiet G s1 k1 hr1, w1, s1.word (os := [256]) (by decide +kernel) (.head _) h256, r1, r2, r3, r4⟩

omit [Host] G in
theorem partner_word {x : Nat × Nat × E} (hx : x.1 < 2 ^ 64) (hf : f < 2 ^ 64) : (if BitVec.ofNat 64 x.1 = BitVec.ofNat 64 f then BitVec.ofNat 64 x.2.1 else BitVec.ofNat 64 x.1) = BitVec.ofNat 64 (partner f x) ∧
    (if ¬BitVec.ofNat 64 x.1 = BitVec.ofNat 64 f then BitVec.ofNat 64 x.1 else BitVec.ofNat 64 x.2.1) = BitVec.ofNat 64 (partner f x) := by
  have e := num_eq (a := x.1) (b := f) hx hf
  unfold partner
  by_cases h : x.1 = f
  · simp [h]
  · simp [h, e]

omit [Host] G in
theorem meets_word {x : Nat × Nat × E} (hx : x.1 < 2 ^ 64) (hy : x.2.1 < 2 ^ 64) (hf : f < 2 ^ 64) : meets f x = true ↔ BitVec.ofNat 64 x.1 = BitVec.ofNat 64 f ∨ BitVec.ofNat 64 x.2.1 = BitVec.ofNat 64 f := by
  rw [num_eq hx hf, num_eq hy hf]
  simp [meets]

omit [Host] G in
/-- The edges' block in the list of a split. -/
theorem split_block (h : Buf st.data.dmem e 5 edgeR l) (hj : k < l.length) : (e.ptr, 40 * e.cap.toNat) ∈ e.block 40 ∧ 40 * k + 40 ≤ 40 * e.cap.toNat := by
  have := h.le
  exact ⟨by rw [block_pos (by omega)]; exact List.mem_singleton_self _, by omega⟩

omit G in
/-- A block of the list is not among those that come before and after it. -/
theorem not_mid {own l1 mid l2 : List (BitVec 64 × Nat)} (hk : KeptC X.c (depth X.c.m0) σ' X.lines own st.data) (e : own = l1 ++ mid ++ l2) {b : BitVec 64 × Nat} (hb : b ∈ mid) : b ∉ l1 ++ l2 := by
  subst e
  exact not_others hk hb

/-- **The first edge of the column** (542): its term is the first of the right factor. -/
theorem term0_turn (F : Callees X Sm Sr) (hf : f < 2 ^ 64) {st : MachineState} (hpc : st.pc = Host.addrOf (X.k + 542)) (S : Sp X σ' p v e gv rv gs es es f rb [] st) (hk : k < es.length) (miss : ∀ i (h : i < es.length), i < k → meets f es[i] = false)
    (hit : meets f es[k] = true) (hcap : 0 < rb.cap.toNat) (h32 : FW X.c st.data 32 gs.length) (h14 : reg st.data .r14 = off e.ptr (40 * k)) (h13 : reg st.data .r13 = off e.ptr (40 * (k + 1))) (h15 : reg st.data .r15 = BitVec.ofNat 64 k)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 es[k].1) (h12 : reg st.data .r12 = BitVec.ofNat 64 es[k].2.1) :
    Goes X (fun st' ↦ SplitCut X (k + 1) σ' p v e gv rv gs es f rb st' ∨ ∃ σ' gv, PushCut X σ' p v e gv rv gs es f rb st') st := by
  have hown := S.grp.bld.kept G
  have hel := S.left.small
  obtain ⟨hc1, hc2⟩ := S.left.cols _ (List.getElem_mem hk)
  have hn := G.sizes.2.2.1
  obtain ⟨bm, hb1⟩ := split_block S.buf hk
  have hbo := edge_sub (X := X) (tmp := [(p, 8 * X.n)] ++ rb.block 32) (v := v) (gv := gv) (rv := rv) _ bm
  have rm : (rb.ptr, 32 * rb.cap.toNat) ∈ rb.block 32 := by rw [block_pos hcap]; exact List.mem_singleton_self _
  have hro := rb_sub (X := X) (p := p) (v := v) (e := e) (gv := gv) (rv := rv) _ rm
  have W := fun i hi ↦ rec_words (i := i) (k := k) S.buf (j := k) hk i rfl hi
  have eo : [(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 = [(p, 8 * X.n)] ++ rb.block 32 ++ (grpBlocks v e gv rv ++ X.rest) := by simp only [Ctx.rest, List.append_assoc]
  have hnr := not_mid hown eo rm
  have hne : (e.ptr, 40 * e.cap.toNat) ≠ (rb.ptr, 32 * rb.cap.toNat) := fun x ↦ hnr (x ▸ by simp only [grpBlocks, List.mem_append]; exact .inr (.inl (.inr (.inl bm))))
  have hap : Apart (off e.ptr (40 * k)) 40 (off rb.ptr 0) 32 := apart_sub (own_apart hown hbo hro hne) (own_live hown hbo).2.1 (own_live hown hro).2.1 (by simp only; omega) (by simp only; omega) (by decide) (by decide)
  have hs1 := others_succ (f := f) hk
  have hs2 := terms_succ (f := f) hk
  have h0 : othersOf f (es.take k) = es.take k := List.filter_eq_self.mpr fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take] at hi
    rw [List.getElem_take, miss i (by omega) (by omega)]; rfl
  have h1 : termsOf f (es.take k) = [] := by
    unfold termsOf
    rw [List.filter_eq_nil_iff.mpr fun x hx ↦ ?_, List.map_nil]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take] at hi
    rw [List.getElem_take, miss i (by omega) (by omega)]; exact Bool.false_ne_true
  rw [ite_eq_right (by rw [hit]; exact Bool.noConfusion), List.append_nil, h0] at hs1
  rw [ite_eq_left hit, h1, List.nil_append] at hs2
  have hl1 : (othersOf f (es.take (k + 1))).length = k := by rw [hs1, List.length_take]; omega
  generalize es[k] = x at *
  obtain ⟨-, pw⟩ := partner_word (f := f) (x := x) (by omega) hf
  generalize hW0 : ([off rb.ptr 0, edgeR x 0, edgeR x 1, edgeR x 2, edgeR x 3, edgeR x 4, BitVec.ofNat 64 f, BitVec.ofNat 64 k, BitVec.ofNat 64 es.length, BitVec.ofNat 64 gs.length, 0, BitVec.ofNat 64 X.n, rb.cap, gv.cap, off e.ptr (40 * k)] : List (BitVec 64)) = vs
  have key : ∀ (lf : Leaf) (st1 : MachineState), (fwsAt term0T lf.S [(256, .lit 1), (576, .ptr 2 0)] && wordsAt term0T lf.S 2 [(0, .ite (.not (.cmp .eq .W64 (.var 20) (.var 25))) (.var 20) (.var 21)), (8, .var 22), (16, .var 23), (24, .var 24)]) = true →
      lf.Holds (term0T.envAt X.k (gh X.c vs) st.data) X.k st1 → Reaches X.s0 st1 → KeptC X.c (depth X.c.m0) σ' X.lines ([(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) st1.data →
      Stay X.c [(256, 264), (720, 728), (576, 584)] ([(p, 8 * X.n)] ++ (grpBlocks v e gv rv ++ X.rest)) st.data st1.data → (∀ i < 32 * rb.cap.toNat, (i < 0 + 0 ∨ 0 + 32 ≤ i) → st1.data.dmem.get? (off rb.ptr i) = st.data.dmem.get? (off rb.ptr i)) →
      Sp X σ' p v e gv rv gs es es f rb (termsOf f (es.take (k + 1))) st1 ∧ FW X.c st1.data 256 1 ∧ FW X.c st1.data 576 rb.ptr.toNat := fun lf st1 ok hl hr1 k1 s1 q1 ↦ by
    subst hW0
    simp only [Bool.and_eq_true] at ok
    obtain ⟨w1, w2, -⟩ := leaf_fws G.H rfl hl ok.1
    obtain ⟨u0, u1, u2, u3, -⟩ := leaf_words hl ok.2 (b := off rb.ptr 0) (n := 32) rfl
    ev at w2 u0 u1 u2 u3
    rw [off_zero] at w2
    rw [show edgeR x 0 = BitVec.ofNat 64 x.1 from rfl, show edgeR x 1 = BitVec.ofNat 64 x.2.1 from rfl, pw] at u0
    have al : ∀ b, b ∈ grpBlocks v e gv rv ∨ b ∈ X.rest → b ∈ [(p, 8 * X.n)] ++ (grpBlocks v e gv rv ++ X.rest) := fun b h ↦ by simp only [List.mem_append] at h ⊢; tauto
    refine ⟨S.step G s1 k1 (fun b h ↦ al b (by simp only [grpBlocks, List.mem_append] at h ⊢; tauto)) hr1 (S.buf.same fun b h ↦ s1.blocks.same (al b (.inl (by simp only [grpBlocks, List.mem_append]; tauto))) le_rfl)
      ⟨s1.word (os := [704]) (by decide +kernel) (.head _) S.hdr.1, s1.word (os := [712]) (by decide +kernel) (.head _) S.hdr.2⟩ ?_, w1, w2⟩
    rw [hs2]
    refine S.rbuf.push (x := (partner f x, x.2.2)) hcap (fun i hi hx ↦ q1 i hi (by simp only [List.length_nil] at hx; omega)) fun i hi ↦ ?_
    interval_cases i
    exacts [at_place u0 rfl, at_place u1 rfl, at_place u2 rfl, at_place u3 rfl]
  have sub1 : ∀ b ∈ [(p, 8 * X.n)] ++ (grpBlocks v e gv rv ++ X.rest), b ∈ [(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := fun b h ↦ by rw [eo]; exact others_sub b h
  refine form_walk (A := term0T) (vs := vs) (rs := [(off e.ptr (40 * k), 40), (off rb.ptr 0, 32)]) (bs := []) G hown S.grp.bld.body.rbp wTerm0 (by subst hW0; rfl) ⟨win_seen G hown hbo (by simp only; omega) (by decide), win_seen G hown hro (by simp only; omega) (by decide), trivial⟩
    ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩ hpc rfl (by subst hW0; exact ⟨h14.trans (by ev), h13.trans (by ev; word), h15, hbx, h12, trivial⟩)
    (by subst hW0; exact ⟨W 0 (by decide), W 1 (by decide), W 2 (by decide), W 3 (by decide), W 4 (by decide), frame_in G.H rfl (.ofNat S.w480), frame_in G.H rfl (.ofNat S.w384), frame_in G.H rfl (.ofNat h32), frame_in G.H rfl (.ofNat S.grp.bld.base.cols), frame_in G.H rfl (.of S.hdr.1 rfl),
      frame_in G.H rfl (.of S.hdr.2 (by ev; rw [off_zero])), frame_in G.H rfl (.of S.grp.groups.hdr.1 rfl), trivial⟩) trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ S.grp.bld.reach
    ⟨⟨8, [(256, 264), (720, 728), (576, 584)], depth X.c.m0, by omega, .inr ⟨2, 0, 32, (rb.ptr, 32 * rb.cap.toNat), 0, 32, by decide +kernel, hro, by subst hW0; rfl, by simp only; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩,
      ⟨8, [(256, 264), (720, 728), (576, 584)], depth X.c.m0, by omega, .inr ⟨2, 0, 32, (rb.ptr, 32 * rb.cap.toNat), 0, 32, by decide +kernel, hro, by subst hW0; rfl, by simp only; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨S1, w1, w2⟩ := key _ _ (by decide +kernel) hl hr1 k1 (s1 _ sub1 hnr) q1
    subst hW0
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [← BitVec.ofNat_add, ofNat_word (by omega), ofNat_word (by omega)] at c1
  · obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.r12, .var 28), (.r14, .var 31), (.r15, .var 26), (.rbx, .var 30)]) (by decide +kernel)
    have e1 : es.take (k + 1) = es := List.take_of_length_le (by omega)
    rw [e1] at hs1 hs2 S1 hl1
    have hB : Buf st1.data.dmem e 5 edgeR (othersOf f es) := by
      have h := S1.buf
      rw [← List.take_append_drop k es] at h
      rw [hs1]; exact h.head
    refine (room0_turn G F ⟨hl.2.2, ⟨S1.grp, S1.left, S1.some, hB, S1.hdr, S1.rbuf, S1.w192, S1.w224, S1.w384, S1.w480⟩, w2, by rw [hs2]; exact w1, r1, r2, by rw [hl1]; exact r3, r4⟩).mono fun _ hx ↦ hx.imp .inr id
  · obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.r13, .ptr 1 40), (.r14, .bin .add .W64 (.var 26) (.lit 1)), (.r15, .var 26), (.rbx, .ptr 0 712)]) (by decide +kernel)
    ev at r1 r2 r3
    refine .done _ (.inl (.inl ⟨hl.2.2, ?_, by omega, by rw [hl1]; omega, by rw [hs2]; exact w1, w2, r1.trans (by word), r2.trans (by word), by rw [hl1]; exact r3, r4.trans (frame_ptr G.H rfl 704)⟩))
    rw [hl1, hs1, List.take_append_drop]
    exact S1

/-- **The search for the first edge of the column** (514). -/
theorem hit_turn (F : Callees X Sm Sr) (hf : f < 2 ^ 64) (hpos : 0 < es.countP (meets f)) (C : HitCut X k σ' p v e gv rv gs es f st) :
    Goes X (fun st' ↦ HitCut X (k + 1) σ' p v e gv rv gs es f st' ∨ (∃ σ' rb, SplitCut X (k + 1) σ' p v e gv rv gs es f rb st') ∨ ∃ σ' gv rb, PushCut X σ' p v e gv rv gs es f rb st') st := by
  obtain ⟨hpc, S, hk, h32, miss, h14, h13, h15⟩ := C
  have hown := S.grp.bld.kept G
  have hel := S.left.small
  obtain ⟨hc1, hc2⟩ := S.left.cols _ (List.getElem_mem hk)
  have hn := G.sizes.2.2.1
  obtain ⟨bm, hb1⟩ := split_block S.buf hk
  have hbo := edge_sub (X := X) (tmp := [(p, 8 * X.n)] ++ (⟨0, 8⟩ : VecHdr).block 32) (v := v) (gv := gv) (rv := rv) _ bm
  have W := fun i hi ↦ rec_words (i := i) (k := k) S.buf (j := k) hk i rfl hi
  have mw := meets_word (f := f) (x := es[k]) (by omega) (by omega) hf
  have hkeep : ∀ st1 : MachineState, Sp X σ' p v e gv rv gs es es f ⟨0, 8⟩ [] st1 → ¬meets f es[k] = true → FW X.c st1.data 32 gs.length → reg st1.data .r14 = off e.ptr (40 * (k + 1)) → reg st1.data .r13 = off e.ptr (40 * (k + 1 + 1)) → reg st1.data .r15 = BitVec.ofNat 64 (k + 1) →
      k + 1 < es.length → st1.pc = Host.addrOf (X.k + 514) → HitCut X (k + 1) σ' p v e gv rv gs es f st1 := fun st1 S1 hm h32 h14 h13 h15 hlt hpc ↦ ⟨hpc, S1, hlt, h32, fun i hi h ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact miss i hi h
      · simpa using hm, h14, h13, h15⟩
  have grow : ∀ (st1 : MachineState), st1.pc = Kraken.label! eventGrowOneSym → retOf st1.data = Host.addrOf (X.k + 542) → Reaches X.s0 st1 → KeptC X.c (depth X.c.m0 + 8) σ' X.lines ([(p, 8 * X.n)] ++ (⟨0, 8⟩ : VecHdr).block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) st1.data →
      Stay X.c [] ([(p, 8 * X.n)] ++ (⟨0, 8⟩ : VecHdr).block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) st.data st1.data → reg st1.data .rdi = gf X.c.m0 704 → reg st1.data .r14 = off e.ptr (40 * k) → reg st1.data .r13 = off e.ptr (40 * (k + 1)) →
      reg st1.data .r15 = BitVec.ofNat 64 k → reg st1.data .rbx = BitVec.ofNat 64 es[k].1 → reg st1.data .r12 = BitVec.ofNat 64 es[k].2.1 → meets f es[k] = true →
      Goes X (fun st' ↦ HitCut X (k + 1) σ' p v e gv rv gs es f st' ∨ (∃ σ' rb, SplitCut X (k + 1) σ' p v e gv rv gs es f rb st') ∨ ∃ σ' gv rb, PushCut X σ' p v e gv rv gs es f rb st') st1 := fun st1 hpc1 hret hr1 k1 s1 hdi g14 g13 g15 gbx g12 hm ↦ by
    have eo : ∀ rb : VecHdr, [(p, 8 * X.n)] ++ rb.block 32 ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 = [(p, 8 * X.n)] ++ rb.block 32 ++ (grpBlocks v e gv rv ++ X.rest) := fun rb ↦ by simp only [Ctx.rest, List.append_assoc]
    refine grow_step (o := 704) (v := ⟨0, 8⟩) (l1 := [(p, 8 * X.n)]) (l2 := grpBlocks v e gv rv ++ X.rest) G.H F.event F.rest (by rw [← eo]; exact k1) hpc1 hdi (by decide) (s1.word (os := [704]) rfl (.head _) S.hdr.1) (s1.word (os := [712]) rfl (.head _) S.hdr.2)
      (GrowFits.of_lt (by decide) (Nat.zero_le _)) hr1 (fun st2 hr2 hab ↦ .inr (refused_sub event_sub hr1 hpc1 hr2 hab)) fun st2 σ2 rb k2 a2 x1 x2 x3 x4 x5 _ ↦ ?_
    have s2 : Stay X.c _ ([(p, 8 * X.n)] ++ (grpBlocks v e gv rv ++ X.rest)) st.data st2.data := s1.trans (Stay.after a2) fun b h ↦ by rw [eo]; exact others_sub b h
    have x3 : rb.cap.toNat = 4 := x3
    have hne := ptr_ne (s := 32) k2 (show 0 < rb.cap.toNat by omega) fun b hx ↦ List.mem_append_left _ (List.mem_append_right _ hx)
    rw [← eo] at k2
    have al : ∀ b, b ∈ grpBlocks v e gv rv ∨ b ∈ X.rest → b ∈ [(p, 8 * X.n)] ++ (grpBlocks v e gv rv ++ X.rest) := fun b h ↦ by simp only [List.mem_append] at h ⊢; tauto
    have S2 : Sp X σ2 p v e gv rv gs es es f rb [] st2 := S.step G s2 k2 (fun b h ↦ al b (by simp only [grpBlocks, List.mem_append] at h ⊢; tauto)) a2.reach (S.buf.same fun b h ↦ s2.blocks.same (al b (.inl (by simp only [grpBlocks, List.mem_append]; tauto))) le_rfl) ⟨x1, x2⟩
      ⟨Nat.zero_le _, by omega, hne, x5, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    refine (term0_turn G F hf (a2.pc.trans hret) S2 hk miss hm (by omega) (s2.word (os := [32]) (by decide +kernel) (.head _) h32) ((a2.regs .r14 rfl).trans g14) ((a2.regs .r13 rfl).trans g13) ((a2.regs .r15 rfl).trans g15) ((a2.regs .rbx rfl).trans gbx) ((a2.regs .r12 rfl).trans g12)).mono
      fun _ hx ↦ hx.imp (fun hx ↦ hx.elim (fun C ↦ .inr (.inl ⟨_, _, C⟩)) fun ⟨_, _, C⟩ ↦ .inr (.inr ⟨_, _, _, C⟩)) id
  refine form_walk (A := hitT) (vs := [off e.ptr (40 * k), edgeR es[k] 0, edgeR es[k] 1, 0, 0, 0, BitVec.ofNat 64 f, BitVec.ofNat 64 k, BitVec.ofNat 64 es.length]) (rs := [(off e.ptr (40 * k), 40)]) (bs := []) G hown S.grp.bld.body.rbp wHit rfl
    ⟨win_seen G hown hbo (by simp only; omega) (by decide), trivial⟩ ⟨trivial, trivial⟩ hpc rfl ⟨h14.trans (by ev), h13.trans (by ev; word), h15, trivial⟩ ⟨W 0 (by decide), W 1 (by decide), frame_in G.H rfl (.ofNat S.w480), frame_in G.H rfl (.ofNat S.w384), trivial⟩ trivial trivial
    (fun _ h ↦ by cases h) rfl rfl ⟨rfl, rfl, trivial, trivial, trivial⟩ S.grp.bld.reach
    ⟨⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩,
      ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.r14, .ptr 1 0), (.r13, .ptr 1 40), (.r15, .var 26), (.rbx, .var 20), (.r12, .var 21)]) (by decide +kernel)
    have d5 := tmpl_reg hl (show wHit.S0.reg .rdi = some (.ptr 0 712) by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 c1
    exact grow st1 hl.2.2.1 hl.2.2.2 hr1 k1 s1 (d5.trans (frame_ptr G.H rfl 704)) r1 (r2.trans (by word)) r3 r4 r5 (mw.mpr (.inl c1))
  · obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.r14, .ptr 1 0), (.r13, .ptr 1 40), (.r15, .var 26), (.rbx, .var 20), (.r12, .var 21)]) (by decide +kernel)
    have d5 := tmpl_reg hl (show wHit.S1.reg .rdi = some (.ptr 0 712) by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 c1
    exact grow st1 hl.2.2.1 hl.2.2.2 hr1 k1 s1 (d5.trans (frame_ptr G.H rfl 704)) r1 (r2.trans (by word)) r3 r4 r5 (mw.mpr (.inr c1))
  all_goals
    obtain ⟨r1, r2, r3, -⟩ := leaf_regs hl (l := [(.r14, .ptr 1 40), (.r13, .ptr 1 80), (.r15, .bin .add .W64 (.var 26) (.lit 1))]) (by decide +kernel)
    obtain ⟨c1, c2, c3, -⟩ := hl.2.1
    ev at r1 r2 r3 c1 c2 c3
    have hm : ¬meets f es[k] = true := fun h ↦ (mw.mp h).elim c3 c2
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
  · exact .done _ (.inl (.inl (hkeep st1 (S.quiet G s1 k1 hr1) hm (s1.word (os := [32]) rfl (.head _) h32) (r1.trans (by word)) (r2.trans (by word)) (r3.trans (by word)) (by omega) hl.2.2)))
  · refine absurd hpos ?_
    rw [Nat.not_lt, Nat.le_zero, List.countP_eq_zero]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases h : i = k
    · subst h; exact hm
    · rw [miss i hi (by omega)]; exact Bool.false_ne_true

end

end

end ProverAsm.Bus.X64.Table.Prove.Form
