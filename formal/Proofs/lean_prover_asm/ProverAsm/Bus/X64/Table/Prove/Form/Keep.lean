module

public import ProverAsm.Bus.X64.Table.Prove.Form.Edges
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Bus.X64.Table.Prove.Form.EdgeWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.EdgeWalks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The zero edges go (261 to 340)

`keep_part`: from `EdgesIn` to `GroupStart`, where the edges of nonzero coefficient are at the head of the buffer, or to `NoEdges`. The list in memory is `kept k ++ es.drop (kept k).length`, `kept k` the first `k` edges less the zero ones.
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

/-- **The edges are ready for the groups** (340): R15 is their number, no group is built. -/
structure GroupStart [Host] (X : Ctx) (σ' : RtState) (v e : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 340)
  bld : Bld X σ' (v.block 32 ++ e.block 40) st
  lin : LinHeld X v st.data
  hdr : HdrAt X st.data 1536 e
  buf : Buf st.data.dmem e 5 edgeR (edgesOf X.t.prods)
  groups : HdrAt X st.data 1152 ⟨0, 8⟩ ∧ FW X.c st.data 1168 0
  some : edgesOf X.t.prods ≠ []
  r15 : reg st.data .r15 = BitVec.ofNat 64 (edgesOf X.t.prods).length
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.n

end

/-- The edges, the zero ones among them. -/
public abbrev Ctx.all (X : Ctx) : List (Nat × Nat × E) := edgeFold X.t.prods

/-- The first `k` edges less the zero ones. -/
def Ctx.kept (X : Ctx) (k : Nat) : List (Nat × Nat × E) := (X.all.take k).filter (·.2.2 ≠ 0)

/-- **While the edges are looked at**: the blocks, the linear part, the header of the edges, the registers that stay; `l` is the list in memory. -/
structure Look [Host] (X : Ctx) (l : List (Nat × Nat × E)) (σ' : RtState) (v e : VecHdr) (st : MachineState) : Prop where
  bld : Bld X σ' (v.block 32 ++ e.block 40) st
  lin : LinHeld X v st.data
  hdr : HdrAt X st.data 1536 e
  buf : Buf st.data.dmem e 5 edgeR l
  rax : reg st.data .rax = e.ptr
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.n
  r14 : reg st.data .r14 = BitVec.ofNat 64 (linOf X.t.coeffs).length

/-- **Two edges at `j`** (315), none before them zero. -/
structure TwoCut [Host] (X : Ctx) (j : Nat) (σ' : RtState) (v e : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 315)
  look : Look X X.all σ' v e st
  even : j % 2 = 0
  le : j + 2 ≤ X.all.length
  nz : X.kept j = X.all.take j
  r15 : reg st.data .r15 = BitVec.ofNat 64 X.all.length
  rcx : reg st.data .rcx = BitVec.ofNat 64 j
  rdx : reg st.data .rdx = BitVec.ofNat 64 (X.all.length / 2 * 2)
  rsi : reg st.data .rsi = off e.ptr (40 * j + 72)

/-- **The last edge** (330), none before it zero. -/
structure LastCut [Host] (X : Ctx) (j : Nat) (σ' : RtState) (v e : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 330)
  look : Look X X.all σ' v e st
  len : X.all.length = j + 1
  nz : X.kept j = X.all.take j
  r15 : reg st.data .r15 = BitVec.ofNat 64 X.all.length
  rcx : reg st.data .rcx = BitVec.ofNat 64 j

/-- **Edge `j` is zero** (986), none before it. -/
structure GapCut [Host] (X : Ctx) (j : Nat) (σ' : RtState) (v e : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 986)
  look : Look X X.all σ' v e st
  lt : j < X.all.length
  nz : X.kept j = X.all.take j
  zero : X.all[j].2.2 = 0
  r15 : reg st.data .r15 = BitVec.ofNat 64 X.all.length
  rcx : reg st.data .rcx = BitVec.ofNat 64 j

/-- **Edge `k`, a zero one before it** (1002). -/
structure DropCut [Host] (X : Ctx) (k : Nat) (σ' : RtState) (v e : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 1002)
  look : Look X (X.kept k ++ X.all.drop (X.kept k).length) σ' v e st
  lt : k < X.all.length
  gap : (X.kept k).length < k
  rcx : reg st.data .rcx = BitVec.ofNat 64 (X.kept k).length
  rdx : reg st.data .rdx = BitVec.ofNat 64 (X.all.length - k)
  rsi : reg st.data .rsi = off e.ptr (40 * k + 32)

/-- **The zero edges are gone** (1015). -/
structure KeptCut [Host] (X : Ctx) (σ' : RtState) (v e : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 1015)
  look : Look X (edgesOf X.t.prods) σ' v e st
  rcx : reg st.data .rcx = BitVec.ofNat 64 (edgesOf X.t.prods).length

section
variable [Host] {X : Ctx} {σ' σ'' : RtState} {st st' : MachineState} {v e : VecHdr} {j k : Nat} {l : List (Nat × Nat × E)} {L : List (Nat × Nat)}

omit [Host] in
theorem kept_succ (hk : k < X.all.length) : X.kept (k + 1) = X.kept k ++ if X.all[k].2.2 ≠ 0 then [X.all[k]] else [] := by
  unfold Ctx.kept
  rw [filter_take_succ X.all _ hk]
  by_cases h : X.all[k].2.2 = 0 <;> simp [h]

omit [Host] in
theorem kept_le : (X.kept k).length ≤ k := (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)

omit [Host] in
theorem kept_all (h : X.all.length ≤ k) : X.kept k = edgesOf X.t.prods := by unfold Ctx.kept; rw [List.take_of_length_le h]; exact (edgesOf_eq _).symm

/-- **The end of the search for a zero edge, or of the removal.** -/
def KeepNext (X : Ctx) (st : MachineState) : Prop := (∃ σ' v e, GroupStart X σ' v e st) ∨ ∃ σ' v e, NoEdges X σ' v e st

section
variable (G : Good X)
include G

public theorem all_facts : (∀ x ∈ X.all, x.1 < X.n ∧ x.2.1 < X.n) ∧ X.all.length < 2 ^ 32 := by
  have h := es_facts G X.t.prods.length
  have hp := G.sizes.2.2.2.2
  rw [show X.es X.t.prods.length = X.all from congrArg edgeFold (List.take_of_length_le le_rfl)] at h
  exact ⟨h.1, by have := h.2; omega⟩

theorem Look.quiet (I : Look X l σ' v e st) (s : Stay X.c L (v.block 32 ++ e.block 40 ++ X.P.tabs ++ X.pv.block 1) st.data st'.data) (hk : KeptC X.c (depth X.c.m0) σ' X.lines (v.block 32 ++ e.block 40 ++ X.P.tabs ++ X.pv.block 1) st'.data)
    (hr : Reaches X.s0 st') (hax : reg st'.data .rax = e.ptr) (hbx : reg st'.data .rbx = BitVec.ofNat 64 X.n) (h14 : reg st'.data .r14 = BitVec.ofNat 64 (linOf X.t.coeffs).length) (h1 : clearAll L baseOs = true := by decide +kernel)
    (h2 : clearAll L [1408, 544, 96] = true := by decide +kernel) (h3 : clearAll L [1536, 1544] = true := by decide +kernel) : Look X l σ' v e st' := by
  have hb : ∀ b ∈ v.block 32 ++ e.block 40, b ∈ v.block 32 ++ e.block 40 ++ X.P.tabs ++ X.pv.block 1 := fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)
  exact ⟨I.bld.step G s hk rest_sub hr h1, I.lin.stay s (fun _ h ↦ hb _ (List.mem_append_left _ h)) h2, I.hdr.stay s h3, I.buf.same fun b h ↦ s.blocks.same (hb _ (List.mem_append_right _ h)) le_rfl, hax, hbx, h14⟩

/-- **No edge was zero.** -/
theorem group_start (I : Look X X.all σ' v e st) (hpc : st.pc = Host.addrOf (X.k + 340)) (hg : HdrAt X st.data 1152 ⟨0, 8⟩ ∧ FW X.c st.data 1168 0) (h0 : 0 < X.all.length) (hz : X.kept X.all.length = X.all.take X.all.length)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 X.all.length) : GroupStart X σ' v e st := by
  have e1 : edgesOf X.t.prods = X.all := by rw [← kept_all le_rfl, hz, List.take_length]
  exact ⟨hpc, I.bld, I.lin, I.hdr, by rw [e1]; exact I.buf, hg, by rw [e1]; exact List.ne_nil_of_length_pos h0, by rw [e1]; exact h15, I.rbx⟩

omit G in
theorem buf_block (h : Buf st.data.dmem e 5 edgeR l) (hj : j + k ≤ l.length) (hk : 0 < k) : (e.ptr, 40 * e.cap.toNat) ∈ v.block 32 ++ e.block 40 ++ X.P.tabs ++ X.pv.block 1 ∧ 40 * j + 40 * k ≤ 40 * e.cap.toNat ∧ (e.ptr, 40 * e.cap.toNat) ∈ e.block 40 := by
  have := h.le
  have bm : (e.ptr, 40 * e.cap.toNat) ∈ e.block 40 := by rw [block_pos (by omega)]; exact List.mem_singleton_self _
  exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ bm)), by omega, bm⟩

omit G in
/-- The words of a record, as a region's. -/
public theorem rec_words {i : Nat} (h : Buf st.data.dmem e 5 edgeR l) (hj : j < l.length) (a : Nat) (ha : 40 * k + 8 * a = 40 * j + 8 * i) (hi : i < 5) : ByteWord st.data.dmem (off e.ptr (40 * k) + BitVec.ofNat 64 (8 * a)) 8 (edgeR l[j] i) := by
  rw [off_add, ha]
  exact .of (h.ws.get hj hi) rfl

/-- **The search for the first zero edge**: two at a time (315). -/
theorem two_turn (C : TwoCut X j σ' v e st) : Eventually (step1 Host.exe) (fun st' ↦ TwoCut X (j + 2) σ' v e st' ∨ (∃ j', LastCut X j' σ' v e st') ∨ (∃ j', GapCut X j' σ' v e st') ∨ GroupStart X σ' v e st') st := by
  obtain ⟨hpc, I, hev, hle, hnz, h15, hcx, hdx, hsi⟩ := C
  have hk := I.bld.kept G
  have hel := (all_facts G).2
  obtain ⟨hbo, hb1, -⟩ := buf_block (X := X) (v := v) I.buf (j := j) (k := 2) hle (by decide)
  have h0 : j < X.all.length := by omega
  have h1 : j + 1 < X.all.length := by omega
  have k1 := kept_succ h0
  have k2 := kept_succ h1
  rw [hnz] at k1
  refine form_walk (A := twoT) (vs := [off e.ptr (40 * j)] ++ (List.range 5).map (edgeR X.all[j]) ++ (List.range 5).map (edgeR X.all[j + 1]) ++ [BitVec.ofNat 64 j, BitVec.ofNat 64 (X.all.length / 2 * 2), BitVec.ofNat 64 X.all.length, e.ptr]) (rs := [(off e.ptr (40 * j), 80)]) (bs := [])
    G hk I.bld.body.rbp wTwo rfl ⟨win_seen G hk hbo (by simp only; omega) (by decide), trivial⟩ ⟨trivial, trivial⟩ hpc rfl ⟨hcx, hdx, h15, I.rax, hsi.trans (by ev; word), trivial⟩
    ⟨rec_words (i := 0) I.buf h0 0 (by omega) (by decide), rec_words (i := 1) I.buf h0 1 (by omega) (by decide), rec_words (i := 2) I.buf h0 2 (by omega) (by decide), rec_words (i := 3) I.buf h0 3 (by omega) (by decide), rec_words (i := 4) I.buf h0 4 (by omega) (by decide),
      rec_words (i := 0) I.buf h1 5 (by omega) (by decide), rec_words (i := 1) I.buf h1 6 (by omega) (by decide), rec_words (i := 2) I.buf h1 7 (by omega) (by decide), rec_words (i := 3) I.buf h1 8 (by omega) (by decide), rec_words (i := 4) I.buf h1 9 (by omega) (by decide), trivial⟩
    trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ I.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1' s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1' s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1' s1 ↦ ?_⟩⟩,
      ⟨8, [(1152, 1176)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1' s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1' s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 33), (.rbx, .reg .rbx), (.r14, .reg .r14), (.r15, .var 32), (.rdx, .var 31)]) (by decide +kernel)
  · obtain ⟨z1, -⟩ := leaf_regs hl (l := [(.rcx, .var 30)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    exact .done _ (.inr (.inr (.inl ⟨j, hl.2.2, I.quiet G s1 k1' hr1 r1 (r2.trans I.rbx) (r3.trans I.r14), h0, hnz, limb_zero.mp c1, r4, z1⟩)))
  · obtain ⟨z1, -⟩ := leaf_regs hl (l := [(.rcx, .bin .add .W64 (.var 30) (.lit 1))]) (by decide +kernel)
    obtain ⟨c1, c2, -⟩ := hl.2.1
    ev at c1 c2 z1
    rw [ite_eq_left fun h ↦ c2 (limb_zero.mpr h), ← take_succ_eq X.all h0] at k1
    exact .done _ (.inr (.inr (.inl ⟨j + 1, hl.2.2, I.quiet G s1 k1' hr1 r1 (r2.trans I.rbx) (r3.trans I.r14), h1, k1, limb_zero.mp c1, r4, z1.trans (by word)⟩)))
  · obtain ⟨z1, z2, -⟩ := leaf_regs hl (l := [(.rcx, .bin .add .W64 (.lit 2) (.var 30)), (.rsi, .ptr 1 152)]) (by decide +kernel)
    obtain ⟨c1, c2, c3, -⟩ := hl.2.1
    ev at c1 c2 c3 z1 z2
    rw [ite_eq_left fun h ↦ c3 (limb_zero.mpr h), ← take_succ_eq X.all h0] at k1
    rw [k1, ite_eq_left fun h ↦ c2 (limb_zero.mpr h), ← take_succ_eq X.all h1] at k2
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
    exact .done _ (.inl ⟨hl.2.2, I.quiet G s1 k1' hr1 r1 (r2.trans I.rbx) (r3.trans I.r14), by omega, by omega, k2, r4, z1.trans (by word), r5, z2.trans (by word)⟩)
  · obtain ⟨w1, w2, w3, -⟩ := leaf_fws G.H rfl hl (l := [(1152, .lit 0), (1160, .lit 8), (1168, .lit 0)]) (by decide +kernel)
    obtain ⟨c0, c1, c2, c3, -⟩ := hl.2.1
    have c0 := (even8 _).symm.trans c0
    have c0 := of_decide_eq_true c0
    ev at c1 c2 c3
    rw [ite_eq_left fun h ↦ c3 (limb_zero.mpr h), ← take_succ_eq X.all h0] at k1
    rw [k1, ite_eq_left fun h ↦ c2 (limb_zero.mpr h), ← take_succ_eq X.all h1] at k2
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
    have e1 : X.all.length = j + 1 + 1 := by omega
    exact .done _ (.inr (.inr (.inr (group_start G (I.quiet G s1 k1' hr1 r1 (r2.trans I.rbx) (r3.trans I.r14)) hl.2.2 ⟨⟨w1, w2⟩, w3⟩ (by omega) (by rw [e1]; exact k2) r4))))
  · obtain ⟨z1, -⟩ := leaf_regs hl (l := [(.rcx, .bin .add .W64 (.lit 2) (.var 30))]) (by decide +kernel)
    obtain ⟨c0, c1, c2, c3, -⟩ := hl.2.1
    have c0 := (even8 _).symm.trans c0
    have c0 := of_decide_eq_false c0
    ev at c1 c2 c3 z1
    rw [ite_eq_left fun h ↦ c3 (limb_zero.mpr h), ← take_succ_eq X.all h0] at k1
    rw [k1, ite_eq_left fun h ↦ c2 (limb_zero.mpr h), ← take_succ_eq X.all h1] at k2
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
    exact .done _ (.inr (.inl ⟨j + 2, hl.2.2, I.quiet G s1 k1' hr1 r1 (r2.trans I.rbx) (r3.trans I.r14), by omega, k2, r4, z1.trans (by word)⟩))

/-- **The last edge** (330). -/
theorem last_turn (C : LastCut X j σ' v e st) : Eventually (step1 Host.exe) (fun st' ↦ GapCut X j σ' v e st' ∨ GroupStart X σ' v e st') st := by
  obtain ⟨hpc, I, hlen, hnz, h15, hcx⟩ := C
  have hk := I.bld.kept G
  have hel := (all_facts G).2
  obtain ⟨hbo, hb1, -⟩ := buf_block (X := X) (v := v) I.buf (j := j) (k := 1) (by omega) (by decide)
  have h0 : j < X.all.length := by omega
  have k1 := kept_succ h0
  rw [hnz] at k1
  refine form_walk (A := lastT) (vs := [off e.ptr (40 * j)] ++ (List.range 5).map (edgeR X.all[j]) ++ [0, 0, 0, 0, 0, BitVec.ofNat 64 j, 0, BitVec.ofNat 64 X.all.length, e.ptr]) (rs := [(off e.ptr (40 * j), 40)]) (bs := [])
    G hk I.bld.body.rbp wLast rfl ⟨win_seen G hk hbo (by simp only; omega) (by decide), trivial⟩ ⟨trivial, trivial⟩ hpc rfl ⟨hcx, h15, I.rax, trivial⟩
    ⟨rec_words (i := 0) I.buf h0 0 (by omega) (by decide), rec_words (i := 1) I.buf h0 1 (by omega) (by decide), rec_words (i := 2) I.buf h0 2 (by omega) (by decide), rec_words (i := 3) I.buf h0 3 (by omega) (by decide), rec_words (i := 4) I.buf h0 4 (by omega) (by decide), trivial⟩
    trivial ⟨by ev; rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]; exact off_congr (by omega), trivial⟩ (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ I.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1' s1 ↦ ?_⟩⟩, ⟨8, [(1152, 1176)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1' s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, z1, -⟩ := leaf_regs hl (l := [(.rax, .var 33), (.rbx, .reg .rbx), (.r14, .reg .r14), (.r15, .var 32), (.rcx, .var 30)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
  · exact .done _ (.inl ⟨hl.2.2, I.quiet G s1 k1' hr1 r1 (r2.trans I.rbx) (r3.trans I.r14), h0, hnz, limb_zero.mp c1, r4, z1⟩)
  · obtain ⟨w1, w2, w3, -⟩ := leaf_fws G.H rfl hl (l := [(1152, .lit 0), (1160, .lit 8), (1168, .lit 0)]) (by decide +kernel)
    rw [ite_eq_left fun h ↦ c1 (limb_zero.mpr h), ← take_succ_eq X.all h0] at k1
    exact .done _ (.inr (group_start G (I.quiet G s1 k1' hr1 r1 (r2.trans I.rbx) (r3.trans I.r14)) hl.2.2 ⟨⟨w1, w2⟩, w3⟩ (by omega) (by rw [hlen]; exact k1) r4))

/-- **The zero edges are gone** (1015). -/
theorem kept_turn (C : KeptCut X σ' v e st) : Eventually (step1 Host.exe) (KeepNext X) st := by
  obtain ⟨hpc, I, hcx⟩ := C
  have hk := I.bld.kept G
  have hel : (edgesOf X.t.prods).length < 2 ^ 32 := by rw [← kept_all le_rfl]; exact kept_le.trans_lt (all_facts G).2
  refine form_walk (A := keptT) (vs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 (edgesOf X.t.prods).length, BitVec.ofNat 64 X.n, BitVec.ofNat 64 (linOf X.t.coeffs).length]) (rs := []) (bs := [])
    G hk I.bld.body.rbp wKept rfl trivial trivial hpc rfl ⟨hcx, I.rbx, I.r14, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ I.bld.reach
    ⟨⟨8, [(1552, 1560), (1152, 1176)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [(1552, 1560), (1152, 1176)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .reg .rax), (.rbx, .var 31), (.r14, .var 32), (.r15, .var 30)]) (by decide +kernel)
    obtain ⟨w1, w2, w3, -⟩ := leaf_fws G.H rfl hl (l := [(1152, .lit 0), (1160, .lit 8), (1168, .lit 0)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    have I1 := I.quiet G s1 k1 hr1 (r1.trans I.rax) r2 r3
    ev at c1
    rw [num_eq (by omega) (by decide)] at c1
  · exact .done _ (.inl ⟨σ', v, e, hl.2.2, I1.bld, I1.lin, I1.hdr, I1.buf, ⟨⟨w1, w2⟩, w3⟩, fun h ↦ c1 (by rw [h]; rfl), r4, r2⟩)
  · exact .done _ (.inr ⟨σ', v, e, hl.2.2, I1.bld, I1.lin, I1.hdr, I1.buf.size, ⟨⟨w1, w2⟩, w3⟩, List.length_eq_zero_iff.mp c1, r3⟩)

/-- **An edge after a zero one** (1002). -/
theorem drop_turn (C : DropCut X k σ' v e st) : Eventually (step1 Host.exe) (fun st' ↦ DropCut X (k + 1) σ' v e st' ∨ KeptCut X σ' v e st') st := by
  obtain ⟨hpc, I, hlt, hgap, hcx, hdx, hsi⟩ := C
  have hk := I.bld.kept G
  have hel := (all_facts G).2
  have hs := kept_succ hlt
  have hll : (X.kept k ++ X.all.drop (X.kept k).length).length = X.all.length := by rw [List.length_append, List.length_drop]; omega
  have hget : (X.kept k ++ X.all.drop (X.kept k).length)[k]'(by omega) = X.all[k] := by
    rw [List.getElem_append_right (by omega), List.getElem_drop]
    congr 1; omega
  have hb := I.buf
  obtain ⟨hbo, hb1, bm⟩ := buf_block (X := X) (v := v) hb (j := k) (k := 1) (by omega) (by decide)
  have hb2 : 40 * (X.kept k).length + 40 ≤ 40 * e.cap.toNat := by omega
  have hw := (own_live hk hbo).2.1
  have W : ∀ i < 5, ByteWord st.data.dmem (off e.ptr (40 * k) + BitVec.ofNat 64 (8 * i)) 8 (edgeR X.all[k] i) := fun i hi ↦ by
    rw [← hget]
    exact rec_words (i := i) (k := k) hb (j := k) (by omega) i rfl hi
  clear hget
  generalize hc : (X.kept k).length = c at *
  generalize hx : X.all[k] = x at *
  generalize hW0 : ([off e.ptr (40 * c), off e.ptr (40 * k), edgeR x 0, edgeR x 1, edgeR x 2, edgeR x 3, edgeR x 4, 0, 0, 0, 0, BitVec.ofNat 64 c, BitVec.ofNat 64 (X.all.length - k), 0, e.ptr] : List (BitVec 64)) = vs
  have hsub : BitVec.ofNat 64 (X.all.length - k) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (X.all.length - (k + 1)) := (num_sub (by omega) (by omega)).trans (num_congr (by omega))
  -- The end, or the next one.
  have fin : ∀ (st1 : MachineState), Look X (X.kept (k + 1) ++ X.all.drop (X.kept (k + 1)).length) σ' v e st1 → reg st1.data .rcx = BitVec.ofNat 64 (X.kept (k + 1)).length → (X.kept (k + 1)).length < k + 1 →
      ((st1.pc = Host.addrOf (X.k + 1015) ∧ BitVec.ofNat 64 (X.all.length - (k + 1)) = 0#64) ∨
        (st1.pc = Host.addrOf (X.k + 1002) ∧ ¬BitVec.ofNat 64 (X.all.length - (k + 1)) = 0#64 ∧ reg st1.data .rdx = BitVec.ofNat 64 (X.all.length - (k + 1)) ∧ reg st1.data .rsi = off e.ptr (40 * k) + 72#64)) →
      DropCut X (k + 1) σ' v e st1 ∨ KeptCut X σ' v e st1 := fun st1 I1 hcx1 hg h ↦ by
    have z : BitVec.ofNat 64 (X.all.length - (k + 1)) = 0#64 ↔ X.all.length - (k + 1) = 0 := num_eq (by omega) (by decide)
    rw [z] at h
    rcases h with ⟨hpc1, h⟩ | ⟨hpc1, h, hd, hs⟩
    · have e1 := kept_all (X := X) (k := k + 1) (by omega)
      rw [e1] at I1 hcx1
      exact .inr ⟨hpc1, ⟨I1.bld, I1.lin, I1.hdr, I1.buf.head, I1.rax, I1.rbx, I1.r14⟩, hcx1⟩
    · exact .inl ⟨hpc1, I1, by omega, hg, hcx1, hd, hs.trans (by word)⟩
  have keepZ : ∀ (lf : Leaf) (st1 : MachineState), regsAt lf.S [(.rax, .var 33), (.rbx, .reg .rbx), (.r14, .reg .r14), (.rcx, .var 30)] = true → lf.Holds (dropT.envAt X.k (gh X.c vs) st.data) X.k st1 → Reaches X.s0 st1 →
      KeptC X.c (depth X.c.m0) σ' X.lines (v.block 32 ++ e.block 40 ++ X.P.tabs ++ X.pv.block 1) st1.data → Stay X.c [] (v.block 32 ++ e.block 40 ++ X.P.tabs ++ X.pv.block 1) st.data st1.data → x.2.2 = 0 →
      Look X (X.kept (k + 1) ++ X.all.drop (X.kept (k + 1)).length) σ' v e st1 ∧ reg st1.data .rcx = BitVec.ofNat 64 (X.kept (k + 1)).length ∧ (X.kept (k + 1)).length < k + 1 := fun lf st1 ok hl hr1 k1 s1 h0 ↦ by
    subst hW0
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl ok
    rw [hs, ite_eq_right (not_not.mpr h0), List.append_nil, hc]
    exact ⟨I.quiet G s1 k1 hr1 r1 (r2.trans I.rbx) (r3.trans I.r14), r4, by omega⟩
  have keepN : ∀ (lf : Leaf) (st1 : MachineState), (regsAt lf.S [(.rax, .var 33), (.rbx, .reg .rbx), (.r14, .reg .r14), (.rcx, .bin .add .W64 (.var 30) (.lit 1))] && wordsAt dropT lf.S 1 [(0, .var 21), (8, .var 22), (16, .var 23), (24, .var 24), (32, .var 25)]) = true →
      lf.Holds (dropT.envAt X.k (gh X.c vs) st.data) X.k st1 → Reaches X.s0 st1 →
      KeptC X.c (depth X.c.m0) σ' X.lines (v.block 32 ++ e.block 40 ++ X.P.tabs ++ X.pv.block 1) st1.data → Stay X.c [] (v.block 32 ++ X.rest) st.data st1.data →
      (∀ i < 40 * e.cap.toNat, (i < 40 * c + 0 ∨ 40 * c + 40 ≤ i) → st1.data.dmem.get? (off e.ptr i) = st.data.dmem.get? (off e.ptr i)) → ¬x.2.2 = 0 →
      Look X (X.kept (k + 1) ++ X.all.drop (X.kept (k + 1)).length) σ' v e st1 ∧ reg st1.data .rcx = BitVec.ofNat 64 (X.kept (k + 1)).length ∧ (X.kept (k + 1)).length < k + 1 := fun lf st1 ok hl hr1 k1 s1 q1 h0 ↦ by
    subst hW0
    simp only [Bool.and_eq_true] at ok
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl ok.1
    obtain ⟨w0, w1, w2, w3, w4, -⟩ := leaf_words hl ok.2 (b := off e.ptr (40 * c)) (n := 40) rfl
    ev at r4 w0 w1 w2 w3 w4
    have hl1 : (X.kept (k + 1)).length = c + 1 := by rw [hs, ite_eq_left h0, List.length_append, hc]; rfl
    have e1 : X.kept (k + 1) ++ X.all.drop (c + 1) = (X.kept k ++ X.all.drop c).set c x := by
      rw [hs, ite_eq_left h0, List.set_append_right _ _ (by omega), hc, Nat.sub_self, List.drop_eq_getElem_cons (show c < X.all.length by omega), List.set_cons_zero, List.append_assoc]
      rfl
    have hb' := hb.set (x := x) (i := c) (by omega) (fun i hi hx ↦ q1 i hi (by omega)) fun i hi ↦ by
      interval_cases i
      exacts [at_place w0 (by omega), at_place w1 (by omega), at_place w2 (by omega), at_place w3 (by omega), at_place w4 (by omega)]
    rw [hl1, e1]
    exact ⟨⟨I.bld.step G s1 k1 (fun _ h ↦ List.mem_append_right _ h) hr1, I.lin.stay s1 fun _ h ↦ List.mem_append_left _ h, I.hdr.stay s1, hb', r1, r2.trans I.rbx, r3.trans I.r14⟩, r4.trans (by word), by omega⟩
  have hk2 : KeptC X.c (depth X.c.m0) σ' X.lines (v.block 32 ++ e.block 40 ++ X.rest) st.data := by rwa [List.append_assoc _ X.P.tabs] at hk
  have sub2 : ∀ b ∈ v.block 32 ++ X.rest, b ∈ v.block 32 ++ e.block 40 ++ X.P.tabs ++ X.pv.block 1 := fun b h ↦ by rw [List.append_assoc _ X.P.tabs]; exact others_sub b h
  have hn := not_others hk2 bm
  refine form_walk (A := dropT) (vs := vs) (rs := [(off e.ptr (40 * c), 40), (off e.ptr (40 * k), 40)]) (bs := [])
    G hk I.bld.body.rbp wDrop (by subst hW0; rfl) ⟨win_seen G hk hbo (by simp only; omega) (by decide), win_seen G hk hbo (by simp only; omega) (by decide), trivial⟩ ⟨⟨.inr (apart_win hw (by simp only; omega) (by simp only; omega) (Nat.succ_pos _) (Nat.succ_pos _) (by omega)), trivial⟩, trivial, trivial⟩
    hpc rfl (by subst hW0; exact ⟨hcx, hdx, I.rax, hsi.trans (by ev; word), trivial⟩)
    (by subst hW0; exact ⟨W 0 (by decide), W 1 (by decide), W 2 (by decide), W 3 (by decide), W 4 (by decide), trivial⟩)
    trivial (by subst hW0; exact ⟨by ev; rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]; exact off_congr (by omega), trivial⟩) (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial, trivial, trivial⟩ I.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩,
      ⟨8, [], depth X.c.m0, by omega, .inr ⟨1, 0, 40, (e.ptr, 40 * e.cap.toNat), 40 * c, 40, by decide +kernel, hbo, by subst hW0; rfl, hb2, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩,
      ⟨8, [], depth X.c.m0, by omega, .inr ⟨1, 0, 40, (e.ptr, 40 * e.cap.toNat), 40 * c, 40, by decide +kernel, hbo, by subst hW0; rfl, hb2, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩, trivial⟩
  · obtain ⟨a1, a2, a3⟩ := keepZ _ _ (by decide +kernel) hl hr1 k1 s1 (by subst hW0; have c2 := hl.2.1.2.1; ev at c2; exact limb_zero.mp c2)
    exact .done _ (fin st1 a1 a2 a3 (.inl ⟨hl.2.2, by subst hW0; have c1 := hl.2.1.1; ev at c1; exact hsub.symm.trans c1⟩))
  · obtain ⟨a1, a2, a3⟩ := keepZ _ _ (by decide +kernel) hl hr1 k1 s1 (by subst hW0; have c2 := hl.2.1.2.1; ev at c2; exact limb_zero.mp c2)
    obtain ⟨d1, d2, -⟩ := leaf_regs hl (l := [(.rdx, .bin .sub .W64 (.var 31) (.lit 1)), (.rsi, .ptr 2 72)]) (by decide +kernel)
    refine .done _ (fin st1 a1 a2 a3 (.inr ⟨hl.2.2, ?_⟩))
    subst hW0; have c1 := hl.2.1.1; ev at c1 d1 d2; exact ⟨fun h ↦ c1 (hsub.trans h), d1.trans hsub, d2⟩
  · obtain ⟨a1, a2, a3⟩ := keepN _ _ (by decide +kernel) hl hr1 k1 (s1 _ sub2 hn) q1 (by subst hW0; have c2 := hl.2.1.2.1; ev at c2; exact fun h ↦ c2 (limb_zero.mpr h))
    exact .done _ (fin st1 a1 a2 a3 (.inl ⟨hl.2.2, by subst hW0; have c1 := hl.2.1.1; ev at c1; exact hsub.symm.trans c1⟩))
  · obtain ⟨a1, a2, a3⟩ := keepN _ _ (by decide +kernel) hl hr1 k1 (s1 _ sub2 hn) q1 (by subst hW0; have c2 := hl.2.1.2.1; ev at c2; exact fun h ↦ c2 (limb_zero.mpr h))
    obtain ⟨d1, d2, -⟩ := leaf_regs hl (l := [(.rdx, .bin .sub .W64 (.var 31) (.lit 1)), (.rsi, .ptr 2 72)]) (by decide +kernel)
    refine .done _ (fin st1 a1 a2 a3 (.inr ⟨hl.2.2, ?_⟩))
    subst hW0; have c1 := hl.2.1.1; ev at c1 d1 d2; exact ⟨fun h ↦ c1 (hsub.trans h), d1.trans hsub, d2⟩

theorem drop_loop (C : DropCut X k σ' v e st) : Eventually (step1 Host.exe) (KeepNext X) st :=
  (loop_down (Inv := fun n st ↦ ∃ k, n = X.all.length - k ∧ DropCut X k σ' v e st) (Q := KeptCut X σ' v e) (fun n st ⟨k, hn, C⟩ ↦ (drop_turn G C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨X.all.length - (k + 1), by have := C.lt; omega, k + 1, rfl, C2⟩) id)
    (X.all.length - k) st ⟨k, rfl, C⟩).bind fun _ C2 ↦ kept_turn G C2

/-- **The first zero edge** (986). -/
theorem gap_turn (C : GapCut X j σ' v e st) : Eventually (step1 Host.exe) (KeepNext X) st := by
  obtain ⟨hpc, I, hlt, hnz, h0, h15, hcx⟩ := C
  have hk := I.bld.kept G
  have hel := (all_facts G).2
  have hs := kept_succ hlt
  rw [ite_eq_right (not_not.mpr h0), List.append_nil] at hs
  have hlen : (X.kept (j + 1)).length = j := by rw [hs, hnz, List.length_take]; omega
  have hall : X.kept (j + 1) ++ X.all.drop (X.kept (j + 1)).length = X.all := by rw [hlen, hs, hnz, List.take_append_drop]
  refine form_walk (A := gapT) (vs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 j, 0, BitVec.ofNat 64 X.all.length, e.ptr]) (rs := []) (bs := [])
    G hk I.bld.body.rbp wGap rfl trivial trivial hpc rfl ⟨hcx, h15, I.rax, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ I.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 33), (.rbx, .reg .rbx), (.r14, .reg .r14), (.rcx, .var 30)]) (by decide +kernel)
    have I1 := I.quiet G s1 k1 hr1 r1 (r2.trans I.rbx) (r3.trans I.r14)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [← BitVec.ofNat_add, ofNat_word (by omega), ofNat_word (by omega)] at c1
  · have e1 : X.kept (j + 1) = edgesOf X.t.prods := kept_all (by omega)
    rw [← hall, e1] at I1
    refine kept_turn G ⟨hl.2.2, ⟨I1.bld, I1.lin, I1.hdr, I1.buf.head, I1.rax, I1.rbx, I1.r14⟩, ?_⟩
    rw [← e1, hlen]; exact r4
  · obtain ⟨d1, d2, -⟩ := leaf_regs hl (l := [(.rdx, .bin .add .W64 (.var 32) (.un .not .W64 (.var 30))), (.rsi, .bin .add .W64 (.lit 72) (.bin .add .W64 (.var 33) (.bin .mul .W64 (.bin .add .W64 (.var 30) (.bin .mul .W64 (.var 30) (.lit 4))) (.lit 8))))]) (by decide +kernel)
    ev at d1 d2
    refine drop_loop G (k := j + 1) ⟨hl.2.2, by rw [hall]; exact I1, by omega, by omega, by rw [hlen]; exact r4, d1.trans ((num_not (by omega) (by omega)).trans (num_congr (by omega))), d2.trans ?_⟩
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, BitVec.add_comm, show e.ptr + BitVec.ofNat 64 ((j + j * 4) * 8) = off e.ptr ((j + j * 4) * 8) from rfl]
    word

/-- **The zero edges go** (261 to 340). -/
public theorem keep_part (C : EdgesIn X σ' v e st) : Eventually (step1 Host.exe) (fun st' ↦ (∃ σ' v e, GroupStart X σ' v e st') ∨ ∃ σ' v e, NoEdges X σ' v e st') st := by
  obtain ⟨hpc, B, hL, hE⟩ := C
  have hk := B.kept G
  have hel := (all_facts G).2
  have hle := hE.buf.le
  have nz0 : X.kept 0 = X.all.take 0 := rfl
  have last : ∀ {j : Nat} {st1 : MachineState}, LastCut X j σ' v e st1 → Eventually (step1 Host.exe) (KeepNext X) st1 := fun C ↦ (last_turn G C).bind fun _ hx ↦ hx.elim (gap_turn G) fun C2 ↦ .done _ (.inl ⟨_, _, _, C2⟩)
  refine form_walk (A := keep0T) (vs := [0, BitVec.ofNat 64 X.all.length, BitVec.ofNat 64 (linOf X.t.coeffs).length, e.ptr, BitVec.ofNat 64 X.n]) (rs := []) (bs := [])
    G hk B.body.rbp wKeep0 rfl trivial trivial hpc rfl trivial ⟨frame_in G.H rfl (.ofNat hE.len), frame_in G.H rfl (.ofNat hL.len), frame_in G.H rfl (.of hE.hdr.2 rfl), frame_in G.H rfl (.ofNat B.base.cols), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl
    ⟨trivial, trivial, trivial, trivial⟩ B.reach
    ⟨⟨8, [(1152, 1176)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · obtain ⟨w1, w2, w3, -⟩ := leaf_fws G.H rfl hl (l := [(1152, .lit 0), (1160, .lit 8), (1168, .lit 0)]) (by decide +kernel)
    obtain ⟨r1, -⟩ := leaf_regs hl (l := [(.r14, .var 21)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    have h0 := (num_eq (by omega) (by decide)).mp c1
    refine .done _ (.inr ⟨σ', v, e, hl.2.2, B.step G s1 k1 rest_sub hr1, hL.stay s1 fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)), hE.hdr.stay s1, hE.buf.size, ⟨⟨w1, w2⟩, w3⟩, ?_, r1⟩)
    have h1 : edgeFold X.t.prods = [] := List.length_eq_zero_iff.mp h0
    rw [edgesOf_eq, h1]; rfl
  all_goals
    obtain ⟨r1, r2, r3, r4, z1, -⟩ := leaf_regs hl (l := [(.rax, .var 22), (.rbx, .var 23), (.r14, .var 21), (.r15, .var 20), (.rcx, .lit 0)]) (by decide +kernel)
    obtain ⟨c1, c2, -⟩ := hl.2.1
    ev at c1 c2
    have hb : ∀ b ∈ v.block 32 ++ e.block 40, b ∈ v.block 32 ++ e.block 40 ++ X.P.tabs ++ X.pv.block 1 := fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)
    have I : Look X X.all σ' v e st1 := ⟨B.step G s1 k1 rest_sub hr1, hL.stay s1 fun _ h ↦ hb _ (List.mem_append_left _ h), hE.hdr.stay s1, hE.buf.same fun b h ↦ s1.blocks.same (hb _ (List.mem_append_right _ h)) le_rfl, r1, r2, r3⟩
    rw [num_eq (by omega) (by decide)] at c1 c2
  · obtain ⟨d1, d2, -⟩ := leaf_regs hl (l := [(.rdx, .bin .and .W64 (.lit 288230376151711742) (.var 20)), (.rsi, .bin .add .W64 (.var 22) (.lit 72))]) (by decide +kernel)
    ev at d1 d2
    have hd : reg st1.data .rdx = BitVec.ofNat 64 (X.all.length / 2 * 2) := d1.trans (by
      rw [BitVec.and_comm]
      apply BitVec.eq_of_toNat_eq
      rw [and_mask (i := 1) (j := 58) (by decide) (by decide) (by rw [ofNat_word (by omega)]; omega), ofNat_word (by omega), ofNat_word (by omega), Nat.pow_one])
    refine (loop_down (Inv := fun n st ↦ ∃ j, n = X.all.length - j ∧ TwoCut X j σ' v e st) (Q := fun st' ↦ (∃ j', LastCut X j' σ' v e st') ∨ (∃ j', GapCut X j' σ' v e st') ∨ GroupStart X σ' v e st')
      (fun n st ⟨j, hn, C⟩ ↦ (two_turn G C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨X.all.length - (j + 2), by have := C.le; omega, j + 2, rfl, C2⟩) id) (X.all.length - 0) st1 ⟨0, rfl, hl.2.2, I, rfl, by omega, nz0, r4, z1, hd, d2⟩).bind fun _ hx ↦ ?_
    rcases hx with ⟨_, C2⟩ | ⟨_, C2⟩ | C2
    · exact last C2
    · exact gap_turn G C2
    · exact .done _ (.inl ⟨_, _, _, C2⟩)
  · exact last (j := 0) ⟨hl.2.2, I, by omega, nz0, r4, z1⟩

#guard_axioms keep_part

end

end

end ProverAsm.Bus.X64.Table.Prove.Form
