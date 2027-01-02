module

public import ProverAsm.Bus.X64.Table.Prove.Form.UsedLin
public import ProverAsm.Bus.X64.Table.Prove.Form.UsedGrp
import all ProverAsm.Bus.X64.Table.Prove.Form.CopyWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.ColWalks
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The columns that a form uses, before they are sorted (756 to 964)

`used_cols`: from `LinUsed` to `Unsorted`, where the `Vec` at 704 has `usedCols`: the linear part's columns, then of each group the left factor and the columns of the right one.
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

/-- The list after `g` groups. -/
abbrev colsTo (X : Ctx) (gs : List (Nat × Lin)) (g : Nat) : List Nat := usedCols (linOf X.t.coeffs) (gs.take g)

/-- **The columns used are in the `Vec` `u`** at 704, not sorted (964). -/
structure Unsorted [Host] (X : Ctx) (u : VecHdr) (σ' : RtState) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 964)
  parts : Parts X (u.block 8) σ' v e gv rv gs st
  hdr : HdrAt X st.data 704 u
  buf : Buf st.data.dmem u 1 oneR (usedCols (linOf X.t.coeffs) gs)
  len : FW X.c st.data 720 (usedCols (linOf X.t.coeffs) gs).length
  rax : reg st.data .rax = u.ptr
  rbx : reg st.data .rbx = BitVec.ofNat 64 (usedCols (linOf X.t.coeffs) gs).length

end

/-- **Group `g`'s turn**, the machine at directive `j`, the list `L` built, with `E` of the other registers. -/
structure ColCut [Host] (X : Ctx) (j g : Nat) (E : MachineData → Prop) (u : VecHdr) (L : List Nat) (σ' : RtState) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + j)
  lt : g < gs.length
  parts : Parts X (u.block 8) σ' v e gv rv gs st
  hdr : HdrAt X st.data 704 u
  buf : Buf st.data.dmem u 1 oneR L
  rbx : reg st.data .rbx = BitVec.ofNat 64 L.length
  rax : reg st.data .rax = u.ptr
  r13 : reg st.data .r13 = off gv.ptr (32 * g)
  r12 : reg st.data .r12 = off gv.ptr (32 * gs.length)
  ext : E st.data

section

theorem usedCols_succ {lin : Lin} {gs : List (Nat × Lin)} {g : Nat} (h : g < gs.length) : usedCols lin (gs.take (g + 1)) = usedCols lin (gs.take g) ++ [(gs.getD g default).1] ++ (gs.getD g default).2.map (·.1) := by
  unfold usedCols
  rw [take_succ_eq gs h, List.flatMap_append, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp

/-- The edges bound the lengths of the right factors. -/
theorem groups_len (n : Nat) : ∀ (fuel : Nat) (es : List (Nat × Nat × E)), ((groupLoop n fuel es).flatMap fun (l, r) ↦ l :: r.map (·.1)).length ≤ (groupLoop n fuel es).length + es.length
  | 0, es => by simp [groupLoop]
  | fuel + 1, es => by
    unfold groupLoop
    split
    · simp
    · have ih := groups_len n fuel (es.filter fun e ↦ !meets (argmaxLast (degrees es) n) e)
      have hs := List.length_eq_length_filter_add (l := es) (meets (argmaxLast (degrees es) n))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_map] at ih ⊢
      omega

theorem groups_num (n : Nat) : ∀ (fuel : Nat) (es : List (Nat × Nat × E)), (groupLoop n fuel es).length ≤ fuel
  | 0, es => by simp [groupLoop]
  | fuel + 1, es => by
    unfold groupLoop
    split
    · simp
    · exact Nat.succ_le_succ (groups_num n fuel _)

theorem usize_sub : (((callsIn tableCode 0 tableCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains ProverX64V3Clmul.Execute.ExecOnce.usizeGrowOneSym = true := by
  set_option maxRecDepth 100000 in decide +kernel

end

section
variable [Host] {X : Ctx} {σ' : RtState} {st : MachineState} {u v e gv : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {L : List Nat} {g Sm Sr : Nat}

/-- **The list stays short.** -/
public theorem cols_len (G : Good X) (ha : gs = groupLoop X.n (edgesOf X.t.prods).length (edgesOf X.t.prods)) : (usedCols (linOf X.t.coeffs) gs).length < 2 ^ 54 := by
  have h1 := lin_lt G
  have h2 := (all_facts G).2
  have h3 : (edgesOf X.t.prods).length ≤ X.all.length := by rw [edgesOf_eq]; exact List.length_filter_le _ _
  have h4 := groups_len X.n (edgesOf X.t.prods).length (edgesOf X.t.prods)
  have h5 : (groupLoop X.n (edgesOf X.t.prods).length (edgesOf X.t.prods)).length ≤ (edgesOf X.t.prods).length := groups_num _ _ _
  rw [← ha] at h4 h5
  unfold usedCols
  rw [List.length_append, List.length_map]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left h4 _) ?_
  omega

omit [Host] in
theorem colsTo_le (g : Nat) : (colsTo X gs g).length ≤ (usedCols (linOf X.t.coeffs) gs).length := by
  unfold colsTo usedCols
  rw [List.length_append, List.length_append]
  refine Nat.add_le_add_left ?_ _
  conv_rhs => rw [← List.take_append_drop g gs, List.flatMap_append, List.length_append]
  omega

/-- **A group's record**, at any state of the body. -/
theorem group_rec (h : GroupsAt X gv rv gs st.data) (hg : g < gs.length) : (gv.ptr, 32 * gv.cap.toNat) ∈ gv.block 32 ∧ 32 * g + 32 ≤ 32 * gv.cap.toNat ∧
    ∀ j < 4, ByteWord st.data.dmem (off gv.ptr (32 * g) + BitVec.ofNat 64 (8 * j)) 8 (grpR (gs.getD g default, rv.getD g default) j) := by
  have h1 := h.buf.le
  have hs := h.same
  rw [List.length_zip, hs, Nat.min_self] at h1
  refine ⟨by rw [block_pos (by omega)]; exact List.mem_singleton_self _, by omega, fun j hj ↦ ?_⟩
  have hz : g < (gs.zip rv).length := by rw [List.length_zip]; omega
  have := h.buf.ws.get hz hj
  rw [off_add]
  refine .of this (congrArg (fun x ↦ (grpR x j).toNat) ?_)
  rw [List.getElem_zip, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg, List.getElem?_eq_getElem (by omega)]
  rfl

theorem Buf.same_u {m : MachineData} (s : Stay X.c ([] : List (Nat × Nat)) (X.own (u.block 8 ++ grpBlocks v e gv rv)) st.data m) (h : Buf st.data.dmem u 1 oneR L) : Buf m.dmem u 1 oneR L :=
  h.same fun b hx ↦ s.blocks.same (by simp only [List.mem_append]; tauto) le_rfl

theorem ColCut.step {j j' : Nat} {E E' : MachineData → Prop} {st' : MachineState} {l : List (Nat × Nat)} (G : Good X) (C : ColCut X j g E u L σ' v e gv rv gs st) (hpc : st'.pc = Host.addrOf (X.k + j')) (s1 : Stay X.c l (X.own (u.block 8 ++ grpBlocks v e gv rv)) st.data st'.data)
    (hk : KeptC X.c (depth X.c.m0) σ' X.lines (X.own (u.block 8 ++ grpBlocks v e gv rv)) st'.data) (hr : Reaches X.s0 st') (h1 : clearAll l baseOs = true) (h2 : clearAll l partOs = true) (h3 : clearAll l [704, 712] = true) (r1 : reg st'.data .rbx = BitVec.ofNat 64 L.length)
    (r2 : reg st'.data .rax = u.ptr) (r3 : reg st'.data .r13 = off gv.ptr (32 * g)) (r4 : reg st'.data .r12 = off gv.ptr (32 * gs.length)) (h5 : E' st'.data) : ColCut X j' g E' u L σ' v e gv rv gs st' :=
  ⟨hpc, C.lt, C.parts.quiet G s1 hk hr h1 h2, C.hdr.stay s1 h3, C.buf.same fun b hx ↦ s1.blocks.same (by simp only [List.mem_append]; tauto) le_rfl, r1, r2, r3, r4, h5⟩

/-- The left factor is in R14, and it has a place. -/
def EPut (x : Nat) (L : List Nat) (u : VecHdr) (m : MachineData) : Prop := reg m .r14 = BitVec.ofNat 64 x ∧ L.length < u.cap.toNat

/-- What a turn starts with: the length at 720. -/
def ELen (X : Ctx) (L : List Nat) (m : MachineData) : Prop := FW X.c m 720 L.length

variable (G : Good X)
include G

/-- The own blocks around the list's. -/
theorem own_u (u : VecHdr) : X.own (u.block 8 ++ grpBlocks v e gv rv) = [] ++ u.block 8 ++ (grpBlocks v e gv rv ++ X.rest) := by
  simp only [Ctx.rest, List.nil_append, List.append_assoc]

/-- **The left factor gets a place** (772 to 780). -/
theorem col_turn (F : Callees X Sm Sr) (hL : L.length < 2 ^ 54) (C : ColCut X 772 g (ELen X L) u L σ' v e gv rv gs st) : Goes X (fun st' ↦ ∃ σ' u, ColCut X 780 g (EPut (gs.getD g default).1 L u) u L σ' v e gv rv gs st') st := by
  have hk := C.parts.bld.kept G
  obtain ⟨gm, hg1, hw⟩ := group_rec C.parts.groups C.lt
  have go : (gv.ptr, 32 * gv.cap.toNat) ∈ X.own (u.block 8 ++ grpBlocks v e gv rv) := parts_sub _ (List.mem_append_left _ (by simp only [grpBlocks, List.mem_append]; tauto))
  have hb := C.buf
  have hle := hb.le
  have hsz := hb.size
  refine form_walk (A := colT) (vs := [off gv.ptr (32 * g), BitVec.ofNat 64 L.length, u.cap, off gv.ptr (32 * gs.length), u.ptr, BitVec.ofNat 64 (gs.getD g default).1]) (rs := [(off gv.ptr (32 * g), 32)]) (bs := []) G hk C.parts.bld.body.rbp wCol rfl
    ⟨win_seen G hk go (by simp only; omega) (by decide), trivial⟩ ⟨trivial, trivial⟩ C.pc rfl ⟨C.rbx, C.r13.trans (by ev), C.r12, C.rax, trivial⟩ ⟨hw 0 (by decide), frame_in G.H rfl (.of C.hdr.1 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl
    ⟨trivial, rfl, trivial⟩ C.parts.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rbx, .var 20), (.rax, .var 23), (.r13, .ptr 1 0), (.r12, .var 22), (.r14, .var 24)]) (by decide +kernel)
    ev at r1 r2 r3 r4 r5 c1
  · exact .done _ (.inl ⟨σ', u, C.step G hl.2.2 s1 k1 hr1 rfl rfl rfl r1 r2 r3 r4 ⟨r5, Nat.lt_of_le_of_ne hle fun e ↦ c1 (by rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq])⟩⟩)
  have hfull : L.length = u.cap.toNat := by rw [← c1, ofNat_word (by omega)]
  have d5 := tmpl_reg hl (show wCol.S1.reg .rdi = some (.ptr 0 712) by decide +kernel)
  have h1 := C.hdr.stay s1
  refine grow_step (o := 704) (v := u) (l1 := []) (l2 := grpBlocks v e gv rv ++ X.rest) G.H F.usize F.rest (by rw [← own_u G]; exact k1) hl.2.2.1 (d5.trans (frame_ptr G.H rfl 704)) (by decide) h1.1 h1.2 (by unfold GrowFits; omega) hr1
    (fun st2 hr2 hab ↦ .inr (refused_sub usize_sub hr1 hl.2.2.1 hr2 hab)) fun st2 σ2 u2 k2 a2 x1 x2 x3 x4 x5 x6 ↦ ?_
  rw [← own_u G] at k2
  have s2 := s1.trans (Stay.after a2) parts_sub
  have q := fun {r x} (hc : calleeSaved r = true) (h : reg st1.data r = x) ↦ (a2.regs r hc).trans h
  have hpos2 : 0 < u2.cap.toNat := by omega
  have hb2 : Buf st2.data.dmem u2 1 oneR L := (hb.same fun b hx ↦ s1.blocks.same (by simp only [List.mem_append]; tauto) le_rfl).grown (n := u.cap.toNat) hle (by omega) x4
    (ptr_ne (s := 8) k2 hpos2 fun b hx ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))) x5 x6
  have P2 := C.parts.step (tmp' := u2.block 8) G s2 k2 (fun _ h ↦ h) a2.reach
  have hh2 : HdrAt X st2.data 704 u2 := ⟨x1, x2⟩
  refine form_walk (A := colGrownT) (vs := [0, BitVec.ofNat 64 L.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), u2.ptr, BitVec.ofNat 64 (gs.getD g default).1]) (rs := []) (bs := []) G k2 P2.bld.body.rbp wColGrown rfl trivial trivial (a2.pc.trans hl.2.2.2) rfl
    ⟨q rfl r1, q rfl r3, q rfl r4, q rfl r5, trivial⟩ ⟨frame_in G.H rfl (.of x2 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial⟩ a2.reach ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, trivial⟩
  obtain ⟨z1, z2, z3, z4, z5, -⟩ := leaf_regs hl3 (l := [(.rbx, .var 20), (.rax, .var 23), (.r13, .var 21), (.r12, .var 22), (.r14, .var 24)]) (by decide +kernel)
  ev at z1 z2 z3 z4 z5
  exact .done _ (.inl ⟨σ2, u2, hl3.2.2, C.lt, P2.quiet G s3 k3 hr3, hh2.stay s3, hb2.same fun b hx ↦ s3.blocks.same (by simp only [List.mem_append]; tauto) le_rfl, z1, z2, z3, z4, z5, by omega⟩)

/-- **The left factor is pushed; the right one's columns have room, and are copied** (780 to 767). -/
theorem put_turn (F : Callees X Sm Sr) (hL : L.length + 1 + (gs.getD g default).2.length < 2 ^ 54) (C : ColCut X 780 g (EPut (gs.getD g default).1 L u) u L σ' v e gv rv gs st) :
    Goes X (fun st' ↦ ∃ σ' u, ColCut X 767 g (fun _ ↦ True) u (L ++ [(gs.getD g default).1] ++ (gs.getD g default).2.map (·.1)) σ' v e gv rv gs st') st := by
  have hk := C.parts.bld.kept G
  obtain ⟨gm, hg1, hw⟩ := group_rec C.parts.groups C.lt
  obtain ⟨h14, hcap⟩ := C.ext
  have hb := C.buf
  have hsz := hb.size
  have hgl : rv.length = gs.length := C.parts.groups.same
  have go : (gv.ptr, 32 * gv.cap.toNat) ∈ X.own (u.block 8 ++ grpBlocks v e gv rv) := parts_sub _ (List.mem_append_left _ (by simp only [grpBlocks, List.mem_append]; tauto))
  have um : (u.ptr, 8 * u.cap.toNat) ∈ u.block 8 := by rw [block_pos (by omega)]; exact List.mem_singleton_self _
  have uo : (u.ptr, 8 * u.cap.toNat) ∈ X.own (u.block 8 ++ grpBlocks v e gv rv) := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ um))
  have hnu := not_parts hk um
  have hne : (gv.ptr, 32 * gv.cap.toNat) ≠ (u.ptr, 8 * u.cap.toNat) := fun h ↦ hnu (h ▸ List.mem_append_left _ (by simp only [grpBlocks, List.mem_append]; tauto))
  have hap : Apart (off gv.ptr (32 * g)) 32 (off u.ptr (8 * L.length)) 8 := apart_sub (own_apart hk go uo hne) (own_live hk go).2.1 (own_live hk uo).2.1 (by simp only; omega) (by simp only; omega) (by decide) (by decide)
  have hsrc : Buf st.data.dmem (rv.getD g default) 4 linR (gs.getD g default).2 := by
    have := C.parts.groups.rights g C.lt
    rwa [List.getD_eq_getElem?_getD (l := gs), List.getElem?_eq_getElem C.lt]
  have hsub : ∀ b ∈ (rv.getD g default).block 32, b ∈ grpBlocks v e gv rv := fun b hx ↦ by
    have : rv.getD g default ∈ rv := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hgl]; exact C.lt)]; exact List.getElem_mem _
    have := (List.mem_flatMap (f := (·.block 32))).mpr ⟨_, this, hx⟩
    simp only [grpBlocks, List.mem_append]; tauto
  have hn58 : (gs.getD g default).2.length < 2 ^ 58 := by have := hsrc.le; have := hsrc.size; omega
  generalize hx : (gs.getD g default).1 = x at *
  -- From the end of the copy to the next group.
  have fin : ∀ {σ2 u2 st3}, Right X g u2 (L ++ [x]) σ2 v e gv rv gs st3 → ColCut X 767 g (fun _ ↦ True) u2 (L ++ [x] ++ (gs.getD g default).2.map (·.1)) σ2 v e gv rv gs st3 := fun h ↦ by
    have hb := h.copy.buf
    rw [List.take_length] at hb
    exact ⟨h.pc, h.lt, h.copy.parts, h.hdr, hb, h.ext.trans (by simp only [List.length_append, List.length_map]), h.rax, h.r13, h.r12, trivial⟩
  have key : ∀ (st1 : MachineState) (L' : List (Nat × Nat)), (∀ bs, (∀ b ∈ bs, b ∈ X.own (u.block 8 ++ grpBlocks v e gv rv)) → (u.ptr, 8 * u.cap.toNat) ∉ bs → Stay X.c [(720, 728)] bs st.data st1.data) →
      (∀ i < 8 * u.cap.toNat, (i < 8 * L.length + 0 ∨ 8 * L.length + 8 ≤ i) → st1.data.dmem.get? (off u.ptr i) = st.data.dmem.get? (off u.ptr i)) → ProverAsm.Runtime.WordAt st1.data.dmem (off (off u.ptr (8 * L.length)) 0) 8 (BitVec.ofNat 64 x).toNat →
      Stay X.c [(720, 728)] (grpBlocks v e gv rv ++ X.rest) st.data st1.data ∧ HdrAt X st1.data 704 u ∧ Buf st1.data.dmem u 1 oneR (L ++ [x]) := fun st1 _ s1 q1 w ↦ by
    have s2 := s1 _ parts_sub hnu
    exact ⟨s2, C.hdr.stay s2, hb.push hcap (fun i hi hx ↦ q1 i (by omega) (by omega)) fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      exact at_place w (by omega)⟩
  refine form_walk (A := colPutT) (vs := [off gv.ptr (32 * g), off u.ptr (8 * L.length), BitVec.ofNat 64 L.length, off gv.ptr (32 * gs.length), u.ptr, BitVec.ofNat 64 x, u.cap, (rv.getD g default).ptr, BitVec.ofNat 64 (gs.getD g default).2.length])
    (rs := [(off gv.ptr (32 * g), 32), (off u.ptr (8 * L.length), 8)]) (bs := []) G hk C.parts.bld.body.rbp wColPut rfl
    ⟨win_seen G hk go (by simp only; omega) (by decide), win_seen G hk uo (by simp only; omega) (by decide), trivial⟩ ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩ C.pc rfl ⟨C.rbx, C.r13.trans (by ev), C.r12, C.rax, h14, trivial⟩
    ⟨hw 2 (by decide), hw 3 (by decide), frame_in G.H rfl (.of C.hdr.1 rfl), frame_in G.H rfl (.of C.hdr.2 rfl), trivial⟩ trivial ⟨by ev; rw [← BitVec.ofNat_mul]; word, trivial⟩ (fun _ h ↦ by cases h) rfl rfl
    ⟨rfl, trivial, trivial, trivial, trivial⟩ C.parts.bld.reach
    ⟨⟨0, [(720, 728)], depth X.c.m0 + 8, by omega, .inr ⟨2, 0, 8, (u.ptr, 8 * u.cap.toNat), 8 * L.length, 8, by decide +kernel, uo, rfl, by simp only; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩,
      ⟨8, [(720, 728)], depth X.c.m0, by omega, .inr ⟨2, 0, 8, (u.ptr, 8 * u.cap.toNat), 8 * L.length, 8, by decide +kernel, uo, rfl, by simp only; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩,
      ⟨8, [(720, 728)], depth X.c.m0, by omega, .inr ⟨2, 0, 8, (u.ptr, 8 * u.cap.toNat), 8 * L.length, 8, by decide +kernel, uo, rfl, by simp only; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩,
      ⟨8, [(720, 728)], depth X.c.m0, by omega, .inr ⟨2, 0, 8, (u.ptr, 8 * u.cap.toNat), 8 * L.length, 8, by decide +kernel, uo, rfl, by simp only; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨w0, -⟩ := leaf_words hl (r := 2) (l := [(0, .var 24)]) (by decide +kernel) (b := off u.ptr (8 * L.length)) (n := 8) rfl
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rbx, .bin .add .W64 (.var 21) (.lit 1)), (.r13, .ptr 1 0), (.r12, .var 22), (.r14, .var 26), (.r15, .var 27)]) (by decide +kernel)
    obtain ⟨w1, -⟩ := leaf_fws G.H rfl hl (l := [(720, .bin .add .W64 (.var 21) (.lit 1))]) (by decide +kernel)
    ev at w0 w1 r1 r2 r3 r4 r5
    rw [← BitVec.ofNat_add] at r1 w1
    obtain ⟨s2, hh, hb1⟩ := key st1 [] s1 q1 w0
    have hsrc1 : Buf st1.data.dmem (rv.getD g default) 4 linR (gs.getD g default).2 := hsrc.same fun b h ↦ s2.blocks.same (List.mem_append_left _ (hsub b h)) le_rfl
    have hl1 : (L ++ [x]).length = L.length + 1 := by rw [List.length_append]; rfl
    have hls := hsrc.le
    have hsub1 : u.cap - (BitVec.ofNat 64 L.length + 1#64) = BitVec.ofNat 64 (u.cap.toNat - (L.length + 1)) := by
      have e : u.cap = BitVec.ofNat 64 u.cap.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      conv_lhs => rw [e]
      rw [← BitVec.ofNat_add, num_sub (by omega) (by omega)]
  -- The buffer grows.
  · obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [hsub1, ofNat_word (by omega), ofNat_word (by omega), num_eq (by omega) (by omega)] at c1
    obtain ⟨d1, d2, d3, d4, -⟩ := leaf_regs hl (l := [(.rsi, .bin .add .W64 (.var 21) (.lit 1)), (.rdx, .var 27), (.rcx, .lit 8), (.r8, .lit 8)]) (by decide +kernel)
    have d5 := tmpl_reg hl (show wColPut.S0.reg .rdi = some (.ptr 0 712) by decide +kernel)
    ev at d1 d2 d3 d4
    rw [← BitVec.ofNat_add] at d1
    refine reserve_vec_step (l1 := []) (l2 := grpBlocks v e gv rv ++ X.rest) (v := u) (size := 8) (o := 704) (n := L.length + 1) (k := (gs.getD g default).2.length) G.H F.used F.rest (by rw [← own_u G]; exact k1) hl.2.2.1
      (d5.trans (frame_ptr G.H rfl 704)) (by decide) hh.1 hh.2 (by rw [d1]; exact ofNat_word (by omega)) (by rw [d2]; exact ofNat_word (by omega)) (by rw [d3]; rfl) (by rw [d4]; rfl) hcap (by omega) (by omega) hr1
      (fun st2 hr2 hab ↦ .inr (refused_sub reserve_sub hr1 hl.2.2.1 hr2 hab)) fun st2 σ2 u2 k2 a2 x1 x2 x3 x4 x5 x6 ↦ ?_
    rw [← own_u G] at k2
    have a2s : Stay X.c _ (grpBlocks v e gv rv ++ X.rest) st1.data st2.data := Stay.after a2
    have s3 := s2.trans a2s fun _ h ↦ h
    have q := fun {r x} (hc : calleeSaved r = true) (h : reg st1.data r = x) ↦ (a2.regs r hc).trans h
    have hpos2 : 0 < u2.cap.toNat := by omega
    have hb2 : Buf st2.data.dmem u2 1 oneR (L ++ [x]) := hb1.grown (n := L.length + 1) (by omega) (by omega) x4 (ptr_ne (s := 8) k2 hpos2 fun b hx ↦ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))) x5 x6
    have P2 := C.parts.step (tmp' := u2.block 8) G s3 k2 (fun _ h ↦ h) a2.reach
    have C2 : Copying X 0 u2 (rv.getD g default) (L ++ [x]) (gs.getD g default).2 σ2 v e gv rv gs st2 :=
      ⟨P2, hsub, hsrc1.same fun b h ↦ a2s.blocks.same (List.mem_append_left _ (hsub b h)) le_rfl, by omega, by rw [List.take_zero, List.map_nil, List.append_nil]; exact hb2, Nat.zero_le _⟩
    have hh2 : HdrAt X st2.data 704 u2 := ⟨x1, x2⟩
    refine form_walk (A := colRoomT) (vs := [0, 0, u2.ptr, 0, 0, 0, BitVec.ofNat 64 (gs.getD g default).2.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), (rv.getD g default).ptr, BitVec.ofNat 64 (L.length + 1)]) (rs := []) (bs := []) G k2 P2.bld.body.rbp wColRoom rfl trivial trivial
      (a2.pc.trans hl.2.2.2) rfl ⟨q rfl r2, q rfl r3, q rfl r4, q rfl r5, trivial⟩ ⟨frame_in G.H rfl (.of x2 rfl), frame_in G.H rfl (.of (a2s.word (os := [720]) rfl (.head _) w1) rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ a2.reach
      ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, trivial⟩
    all_goals
      obtain ⟨c2, -⟩ := hl3.2.1
      obtain ⟨z1, z2, z3, z4, z5, z6, -⟩ := leaf_regs hl3 (l := [(.rbx, .var 29), (.rax, .var 21), (.r13, .var 26), (.r12, .var 27), (.r14, .var 28), (.r15, .var 25)]) (by decide +kernel)
      ev at z1 z2 z3 z4 z5 z6 c2
      rw [ofNat_word (by omega), show (5#64 : BitVec 64).toNat = 5 from rfl] at c2
      have z1 := z1.trans (congrArg (BitVec.ofNat 64) hl1.symm)
    · exact (right_many G (by omega) ⟨hl3.2.2, C.lt, C2.quiet G s3 k3 hr3, hh2.stay s3, z2, z3, z4, z5, z6, z1, by omega⟩).mono fun _ h ↦ .inl ⟨_, _, fin h⟩
    · exact (right_few G ⟨hl3.2.2, C.lt, C2.quiet G s3 k3 hr3, hh2.stay s3, z2, z3, z4, z5, z6, z1, by omega⟩).mono fun _ h ↦ .inl ⟨_, _, fin h⟩
  all_goals
    have P1 := C.parts.step (tmp' := u.block 8) G s2 k1 (fun _ h ↦ h) hr1
    obtain ⟨r6, -⟩ := leaf_regs hl (l := [(.rax, .var 23)]) (by decide +kernel)
    have r1 := r1.trans (congrArg (BitVec.ofNat 64) hl1.symm)
    ev at r6
  · obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [num_eq (by omega) (by decide)] at c1
    have e0 : (gs.getD g default).2 = [] := List.length_eq_zero_iff.mp c1
    exact .done _ (.inl ⟨σ', u, hl.2.2, C.lt, P1, hh, by rw [e0, List.map_nil, List.append_nil]; exact hb1, by rw [e0, List.map_nil, List.append_nil]; exact r1, r6, r2, r3, trivial⟩)
  all_goals
    obtain ⟨c3, c2, c1, -⟩ := hl.2.1
    ev at c1 c2 c3
    rw [hsub1, ofNat_word (by omega), ofNat_word (by omega), num_eq (by omega) (by omega)] at c1
    rw [num_eq (by omega) (by decide)] at c2
    rw [ofNat_word (by omega), show (5#64 : BitVec 64).toNat = 5 from rfl] at c3
    have C2 : Copying X 0 u (rv.getD g default) (L ++ [x]) (gs.getD g default).2 σ' v e gv rv gs st1 := ⟨P1, hsub, hsrc1, by omega, by rw [List.take_zero, List.map_nil, List.append_nil]; exact hb1, Nat.zero_le _⟩
  · exact (right_few G ⟨hl.2.2, C.lt, C2, hh, r6, r2, r3, r4, r5, r1, by omega⟩).mono fun _ h ↦ .inl ⟨_, _, fin h⟩
  · exact (right_many G (by omega) ⟨hl.2.2, C.lt, C2, hh, r6, r2, r3, r4, r5, r1, by omega⟩).mono fun _ h ↦ .inl ⟨_, _, fin h⟩

/-- What a turn comes to. -/
def ColNext (X : Ctx) (g : Nat) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop :=
  (∃ σ' u, ColCut X 772 g (ELen X (colsTo X gs g)) u (colsTo X gs g) σ' v e gv rv gs st) ∨ ∃ σ' u, Unsorted X u σ' v e gv rv gs st

/-- **The next group, or the end** (767 to 772 or 964). -/
theorem next_turn (hL : L.length < 2 ^ 54) (hc : L = colsTo X gs (g + 1)) (C : ColCut X 767 g (fun _ ↦ True) u L σ' v e gv rv gs st) : Eventually (step1 Host.exe) (ColNext X (g + 1) v e gv rv gs) st := by
  have hk := C.parts.bld.kept G
  have h1 := C.parts.groups.buf.le
  have h2 := C.parts.groups.buf.size
  have hlt := C.lt
  rw [List.length_zip, C.parts.groups.same, Nat.min_self] at h1
  refine form_walk (A := nextT) (vs := [0, BitVec.ofNat 64 L.length, off gv.ptr (32 * g), off gv.ptr (32 * gs.length), u.ptr]) (rs := []) (bs := []) G hk C.parts.bld.body.rbp wNext rfl trivial trivial C.pc rfl ⟨C.rbx, C.r13, C.r12, C.rax, trivial⟩ trivial trivial trivial
    (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ C.parts.bld.reach
    ⟨⟨8, [(720, 728)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [(720, 728)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rbx, .var 20), (.rax, .var 23), (.r13, .bin .add .W64 (.lit 32) (.var 21)), (.r12, .var 22)]) (by decide +kernel)
    obtain ⟨w1, -⟩ := leaf_fws G.H rfl hl (l := [(720, .var 20)]) (by decide +kernel)
    ev at r1 r2 r3 r4 c1 w1
    have e1 : 32#64 + off gv.ptr (32 * g) = off gv.ptr (32 * (g + 1)) := by word
    rw [e1] at c1 r3
    rw [off_eq (by omega) (by omega)] at c1
    rw [ofNat_word (by omega)] at w1
    have hb1 : Buf st1.data.dmem u 1 oneR L := C.buf.same fun b hx ↦ s1.blocks.same (by simp only [List.mem_append]; tauto) le_rfl
  · have e2 : colsTo X gs (g + 1) = usedCols (linOf X.t.coeffs) gs := by unfold colsTo; rw [List.take_of_length_le (by omega)]
    rw [e2] at hc
    subst hc
    exact .done _ (.inr ⟨σ', u, hl.2.2, C.parts.quiet G s1 k1 hr1, C.hdr.stay s1, hb1, w1, r2, r1⟩)
  · subst hc
    exact .done _ (.inl ⟨σ', u, hl.2.2, by omega, C.parts.quiet G s1 k1 hr1, C.hdr.stay s1, hb1, r1, r2, r3, r4, w1⟩)

/-- **All columns** (756 to 964). -/
public theorem used_cols (F : Callees X Sm Sr) (ha : gs = groupLoop X.n (edgesOf X.t.prods).length (edgesOf X.t.prods)) (C : LinUsed X u σ' v e gv rv gs st) : Goes X (fun st' ↦ ∃ σ' u, Unsorted X u σ' v e gv rv gs st') st := by
  have hT := cols_len G ha
  have hS : ∀ {g st}, ColNext X g v e gv rv gs st → Goes X (fun st' ↦ ∃ σ' u, Unsorted X u σ' v e gv rv gs st') st := fun {g st} h ↦
    loop_down (Inv := fun n st ↦ ∃ g σ' u, n = gs.length - g ∧ ColCut X 772 g (ELen X (colsTo X gs g)) u (colsTo X gs g) σ' v e gv rv gs st) (Q := fun st' ↦ (∃ σ' u, Unsorted X u σ' v e gv rv gs st') ∨ TableRefused X.k X.s0 st') (fun n st ⟨g, σ', u, hn, C⟩ ↦ by
      have hs : colsTo X gs (g + 1) = colsTo X gs g ++ _ ++ _ := usedCols_succ C.lt
      have h1 := colsTo_le (X := X) (gs := gs) (g + 1)
      have h2 := colsTo_le (X := X) (gs := gs) g
      have h3 := congrArg List.length hs
      simp only [List.length_append, List.length_map, List.length_singleton] at h3
      refine (col_turn G F (by omega) C).bind fun _ hx ↦ ?_
      rcases hx with ⟨_, _, C1⟩ | hx
      swap
      · exact .done _ (.inr (.inr hx))
      refine (put_turn G F (by omega) C1).bind fun _ hx ↦ ?_
      rcases hx with ⟨_, _, C2⟩ | hx
      swap
      · exact .done _ (.inr (.inr hx))
      refine (next_turn G (by rw [← hs]; omega) hs.symm C2).mono fun _ hx ↦ ?_
      rcases hx with ⟨σ3, u3, C3⟩ | hx
      · exact .inl ⟨gs.length - (g + 1), by have := C.lt; omega, g + 1, σ3, u3, rfl, C3⟩
      · exact .inr (.inl hx)) _ st |> fun k ↦ h.elim (fun ⟨σ', u, C⟩ ↦ k ⟨g, σ', u, rfl, C⟩) fun h ↦ .done _ (.inl h)
  have h1 := C.parts.groups.buf.le
  have h2 := C.parts.groups.buf.size
  rw [List.length_zip, C.parts.groups.same, Nat.min_self] at h1
  have hN := lin_lt G
  have e0 : colsTo X gs 0 = (linOf X.t.coeffs).map (·.1) := by unfold colsTo usedCols; rw [List.take_zero, List.flatMap_nil, List.append_nil]
  have l0 : (colsTo X gs 0).length = (linOf X.t.coeffs).length := by rw [e0, List.length_map]
  have hk := C.parts.bld.kept G
  refine form_walk (A := usedLinT) (vs := [0, 0, u.ptr, 0, 0, 0, BitVec.ofNat 64 (linOf X.t.coeffs).length, gv.ptr, BitVec.ofNat 64 gs.length]) (rs := []) (bs := []) G hk C.parts.bld.body.rbp wUsedLin rfl trivial trivial C.pc rfl ⟨C.rax, C.r14, C.r13, C.r12, trivial⟩ trivial trivial trivial
    (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ C.parts.bld.reach
    ⟨⟨8, [(704, 728)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [(704, 728)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, -⟩ := leaf_regs hl (l := [(.rbx, .var 25), (.rax, .var 21)]) (by decide +kernel)
    obtain ⟨w1, w2, w3, -⟩ := leaf_fws G.H rfl hl (l := [(704, .var 25), (712, .var 21), (720, .var 25)]) (by decide +kernel)
    ev at r1 r2 w1 w2 w3 c1
    rw [num_eq (by omega) (by decide)] at c1
    rw [← C.cap] at w1
    rw [ofNat_word (by omega)] at w3
    have hb1 : Buf st1.data.dmem u 1 oneR (colsTo X gs 0) := by rw [e0]; exact C.buf.same fun b hx ↦ s1.blocks.same (by simp only [List.mem_append]; tauto) le_rfl
    have P1 := C.parts.quiet G s1 k1 hr1
  · obtain rfl : gs = [] := List.length_eq_zero_iff.mp c1
    exact .done _ (.inl ⟨σ', u, hl.2.2, P1, ⟨w1, w2⟩, hb1, l0 ▸ w3, r2, l0 ▸ r1⟩)
  · obtain ⟨r3, r4, -⟩ := leaf_regs hl (l := [(.r13, .var 26), (.r12, .bin .add .W64 (.var 26) (.bin .shl .W64 (.var 27) (.lit 5)))]) (by decide +kernel)
    ev at r3 r4
    exact hS (g := 0) (.inl ⟨σ', u, hl.2.2, by omega, P1, ⟨w1, w2⟩, hb1, l0 ▸ r1, r2, r3.trans off_zero.symm, r4.trans (by word), by unfold ELen; rw [l0]; exact w3⟩)

#guard_axioms used_cols

end

end ProverAsm.Bus.X64.Table.Prove.Form
