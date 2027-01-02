module

public import ProverAsm.Bus.X64.Table.Prove.Form.Dedup
public import ProverAsm.Bus.X64.Table.Prove.Form.RecWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.RecWalks
import ProverAsm.Bus.X64.Table.Prove.Put
import all ProverAsm.Contract.Bus.Equiv
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The record of a table (969 to 84 or 1180)

`record_part`: from `UsedDone`, where the form is built, to the head of the loop over the tables with one table more (`FormCut`), or to its end (`FormsCut`).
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


/-- The blocks of the form that is built. -/
abbrev recBlocks (u v gv : VecHdr) (rv : List VecHdr) : List (BitVec 64 × Nat) := u.block 8 ++ (v.block 32 ++ (gv.block 32 ++ rv.flatMap (·.block 32)))

/-- **The form is built, the edges are freed** (50). -/
structure Built [Host] (X : Ctx) (σ' : RtState) (u v gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (L : List Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 50)
  bld : Bld X σ' (recBlocks u v gv rv) st
  lin : LinHeld X v st.data
  same : rv.length = gs.length
  gbuf : Buf st.data.dmem gv 4 grpR (gs.zip rv)
  rights : ∀ i (h : i < gs.length), Buf st.data.dmem (rv.getD i default) 4 linR gs[i].2
  ubuf : Buf st.data.dmem u 1 oneR L
  gw : FW X.c st.data 1488 gv.cap.toNat ∧ FW X.c st.data 1496 gv.ptr.toNat ∧ FW X.c st.data 1504 gs.length
  uw : FW X.c st.data 640 u.cap.toNat ∧ FW X.c st.data 648 u.ptr.toNat ∧ FW X.c st.data 656 L.length
  r14 : reg st.data .r14 = reg X.c.m0 .r8
  r15 : reg st.data .r15 = X.P.tables

/-- The buffers of the table. -/
def bufsOf (u v gv : VecHdr) (rv : List VecHdr) : TableBufs := ⟨(v.ptr, v.cap.toNat), (gv.ptr, gv.cap.toNat), rv.map fun r ↦ (r.ptr, r.cap.toNat), (u.ptr, u.cap.toNat), none⟩

section

/-! ## The form in memory -/

theorem mem_dedup : ∀ {l : List Nat} {x : Nat}, x ∈ dedupSorted l → x ∈ l
  | [], _, h => h
  | [_], _, h => h
  | a :: b :: l, x, h => by
    rw [dedupSorted] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedup h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedup h)

theorem filter_block {p : BitVec 64} {v : VecHdr} {s : Nat} (hs : 0 < s) (hp : p = v.ptr) : [(p, s * v.cap.toNat)].filter (fun r : BitVec 64 × Nat ↦ 0 < r.2) = v.block s := by
  subst hp
  by_cases h : 0 < v.cap.toNat
  · rw [block_pos h, List.filter_cons, ite_eq_left (by simpa using Nat.mul_pos hs h), List.filter_nil]
  · have h0 : v.cap.toNat = 0 := by omega
    have h1 : v.cap = 0 := BitVec.eq_of_toNat_eq h0
    unfold VecHdr.block
    rw [h0, Nat.mul_zero, ite_eq_left h1]; rfl

theorem rights_blocks : ∀ rv : List VecHdr, ((rv.map fun r ↦ (r.ptr, r.cap.toNat)).map fun r : BitVec 64 × Nat ↦ (r.1, 32 * r.2)).filter (fun r : BitVec 64 × Nat ↦ 0 < r.2) = rv.flatMap (·.block 32)
  | [] => rfl
  | r :: rv => by
    rw [List.flatMap_cons, ← rights_blocks rv, ← filter_block (s := 32) (v := r) (by decide) rfl, ← List.filter_append]
    rfl

theorem bufs_blocks (u v gv : VecHdr) (rv : List VecHdr) : (bufsOf u v gv rv).blocks.Perm (recBlocks u v gv rv) := by
  have e : (bufsOf u v gv rv).blocks = v.block 32 ++ rv.flatMap (·.block 32) ++ (gv.block 32 ++ u.block 8) := by
    rw [← filter_block (s := 32) (v := v) (by decide) rfl, ← filter_block (s := 32) (v := gv) (by decide) rfl, ← filter_block (s := 8) (v := u) (by decide) rfl, ← rights_blocks, ← List.filter_append, ← List.filter_append, ← List.filter_append]
    unfold bufsOf TableBufs.blocks
    simp
  rw [e]
  exact List.perm_iff_count.mpr fun a ↦ by simp only [recBlocks, List.count_append]; omega

section
variable {d : DataMem} {p : BitVec 64}

theorem bufAt_of {α : Type} [Inhabited α] {K n : Nat} {r : α → Nat → BitVec 64} {l : List α} {v : VecHdr} (h : Buf d v K r l) (hc : v.cap.toNat < 2 ^ 63) (h0 : ProverAsm.Runtime.WordAt d p 8 v.cap.toNat) (h1 : ProverAsm.Runtime.WordAt d (off p 8) 8 v.ptr.toNat)
    (h2 : ProverAsm.Runtime.WordAt d (off p 16) 8 n) (hn : n = l.length) : BufAt d p (v.ptr, v.cap.toNat) n := by
  have hle := h.le
  have hu := usizeAt_of_wordAt h0 (by omega)
  exact ⟨⟨v.cap.toNat, hu, usizeAt_of_wordAt h1 (BitVec.isLt _), usizeAt_of_wordAt h2 (by omega), by omega, hc, h.ne, h.al⟩, hu⟩

theorem ws_usize [Host] {u : VecHdr} {L : List Nat} (h : Buf d u 1 oneR L) (hL : ∀ x ∈ L, x < 2 ^ 64) : ∀ i (h : i < L.length), UsizeAt d (off u.ptr (8 * i)) L[i] := fun i hi ↦ by
  have h1 := getD_word h hi
  rw [getD_eq' hi, ofNat_word (hL _ (List.getElem_mem hi))] at h1
  exact usizeAt_of_wordAt h1 (hL _ (List.getElem_mem hi))

end

section
variable [Host] {X : Ctx} {σ' : RtState} {st : MachineState} {u v e gv : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {L : List Nat} {Sm Sr : Nat}

/-- **The `Vec`s move, the edges' buffer is freed** (969 to 50). -/
theorem move_turn (G : Good X) (F : Callees X Sm Sr) (C : Lst X 969 (fun _ ↦ True) u L σ' v e gv rv gs st) : Eventually (step1 Host.exe) (fun st' ↦ ∃ σ', Built X σ' u v gv rv gs L st') st := by
  have hk := C.parts.bld.kept G
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hg := C.parts.groups
  have sub1 : ∀ b ∈ recBlocks u v gv rv ++ X.rest, b ∈ X.own (u.block 8 ++ grpBlocks v e gv rv) := fun b h ↦ by simp only [recBlocks, grpBlocks, Ctx.rest, List.mem_append] at h ⊢; tauto
  -- What a step that leaves these blocks gives.
  have key : ∀ {σ2 : RtState} {st2 : MachineState} {l : List (Nat × Nat)}, st2.pc = Host.addrOf (X.k + 50) → Stay X.c l (recBlocks u v gv rv ++ X.rest) st.data st2.data → KeptC X.c (depth X.c.m0) σ2 X.lines (X.own (recBlocks u v gv rv)) st2.data → Reaches X.s0 st2 →
      clearAll l baseOs = true → clearAll l [1408, 544, 96] = true → (FW X.c st2.data 1488 gv.cap.toNat ∧ FW X.c st2.data 1496 gv.ptr.toNat ∧ FW X.c st2.data 1504 gs.length) → (FW X.c st2.data 640 u.cap.toNat ∧ FW X.c st2.data 648 u.ptr.toNat ∧ FW X.c st2.data 656 L.length) →
      reg st2.data .r14 = reg X.c.m0 .r8 → reg st2.data .r15 = X.P.tables → Built X σ2 u v gv rv gs L st2 := fun {σ2 st2 l} hpc s k hr c1 c2 g1 g2 r1 r2 ↦ by
    have sb : ∀ {b}, b ∈ recBlocks u v gv rv → Same st.data.dmem st2.data.dmem b.1 b.2 := fun h ↦ s.blocks.same (List.mem_append_left _ h) le_rfl
    refine ⟨hpc, C.parts.bld.step G s k (fun b h ↦ List.mem_append_right _ h) hr c1, C.parts.lin.stay s (fun b h ↦ List.mem_append_left _ (by simp only [recBlocks, List.mem_append]; tauto)) c2, hg.same,
      hg.buf.same fun b h ↦ sb (by simp only [recBlocks, List.mem_append]; tauto), fun i hi ↦ (hg.rights i hi).same fun b h ↦ sb ?_, C.buf.same fun b h ↦ sb (by simp only [recBlocks, List.mem_append]; tauto), g1, g2, r1, r2⟩
    have h2 : i < rv.length := by rw [hg.same]; exact hi
    have h3 : rv.getD i default ∈ rv := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; exact List.getElem_mem h2
    have := (List.mem_flatMap (f := (·.block 32))).mpr ⟨_, h3, h⟩
    simp only [recBlocks, List.mem_append]; tauto
  refine form_walk (A := moveT) (vs := [gotAddr "free", gv.cap, gv.ptr, BitVec.ofNat 64 gs.length, u.cap, u.ptr, BitVec.ofNat 64 L.length, e.cap, e.ptr, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := [(gotAddr "free", 8)]) (bs := [(1488, 16), (640, 16)]) G hk C.parts.bld.body.rbp wMove rfl
    ⟨got_seen G.H hk hsy, trivial⟩ ⟨trivial, trivial⟩ C.pc rfl ⟨C.r14, C.r15, trivial⟩
    ⟨?_, frame_in G.H rfl (.of hg.hdr.1 rfl), frame_in G.H rfl (.of hg.hdr.2 rfl), frame_in G.H rfl (.ofNat hg.len), frame_in G.H rfl (.of C.hdr.1 rfl), frame_in G.H rfl (.of C.hdr.2 rfl), frame_in G.H rfl (.ofNat C.len), frame_in G.H rfl (.of C.parts.hdr.1 rfl),
      frame_in G.H rfl (.of C.parts.hdr.2 rfl), trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) rfl (by decide +kernel) ⟨trivial, rfl, trivial⟩ C.parts.bld.reach
    ⟨⟨8, [(640, 664), (1488, 1512)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨0, [(640, 664), (1488, 1512)], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · show ByteWord st.data.dmem (gotAddr "free" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "free").toBitVec
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label hk hsy
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, -⟩ := leaf_regs hl (l := [(.r14, .var 30), (.r15, .var 31)]) (by decide +kernel)
    obtain ⟨w1, w2, w3, w4, w5, w6, -⟩ := leaf_fws G.H rfl hl (l := [(1488, .var 20), (1496, .var 21), (1504, .var 22), (640, .var 23), (648, .var 24), (656, .var 25)]) (by decide +kernel)
    have hL := C.sizes
    have hgl := hg.buf.le
    have hgs := hg.buf.size
    rw [List.length_zip, hg.same, Nat.min_self] at hgl
    ev at c1 r1 r2 w1 w2 w3 w4 w5 w6
    rw [ofNat_word (by omega)] at w3 w6
  · have e0 : e.block 40 = [] := by unfold VecHdr.block; exact ite_eq_left c1
    refine .done _ ⟨σ', key hl.2.2 (s1.sub sub1) ?_ hr1 (by decide +kernel) (by decide +kernel) ⟨w1, w2, w3⟩ ⟨w4, w5, w6⟩ r1 r2⟩
    have eo : X.own (u.block 8 ++ grpBlocks v e gv rv) = X.own (recBlocks u v gv rv) := by simp only [grpBlocks, recBlocks, e0, List.nil_append]
    rw [← eo]; exact k1
  · obtain ⟨r3, -⟩ := leaf_regs hl (l := [(.rdi, .var 27)]) (by decide +kernel)
    ev at r3
    have hc : 0 < e.cap.toNat := Nat.pos_of_ne_zero fun h ↦ c1 (BitVec.eq_of_toNat_eq h)
    have eb : e.block 40 = [(e.ptr, 40 * e.cap.toNat)] := block_pos hc
    have eo : X.own (u.block 8 ++ grpBlocks v e gv rv) = (u.block 8 ++ v.block 32) ++ [(e.ptr, 40 * e.cap.toNat)] ++ ((gv.block 32 ++ rv.flatMap (·.block 32)) ++ X.rest) := by simp only [grpBlocks, eb, Ctx.rest, List.append_assoc]
    have eo2 : X.own (recBlocks u v gv rv) = (u.block 8 ++ v.block 32) ++ ((gv.block 32 ++ rv.flatMap (·.block 32)) ++ X.rest) := by simp only [recBlocks, Ctx.rest, List.append_assoc]
    have hnb := not_mid hk eo (List.mem_singleton_self _)
    refine free_step G.H F.free F.libc k1 (b := (e.ptr, 40 * e.cap.toNat)) (eo ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)) : _ ∈ X.own (u.block 8 ++ grpBlocks v e gv rv)) hl.2.2.1 r3 hr1 fun st2 σ2 k2 a2 ↦ ?_
    have hin : ∀ b ∈ X.own (recBlocks u v gv rv), b ∈ (X.own (u.block 8 ++ grpBlocks v e gv rv)).filter (· ∉ [(e.ptr, 40 * e.cap.toNat)]) := fun b h ↦ by
      have h : b ∈ (u.block 8 ++ v.block 32) ++ ((gv.block 32 ++ rv.flatMap (·.block 32)) ++ X.rest) := eo2 ▸ h
      refine List.mem_filter.mpr ⟨(eo ▸ others_sub b h : b ∈ X.own (u.block 8 ++ grpBlocks v e gv rv)), decide_eq_true fun x ↦ hnb (List.mem_singleton.mp x ▸ h)⟩
    have hnd : (X.own (recBlocks u v gv rv)).Nodup := by
      have : (X.own (u.block 8 ++ grpBlocks v e gv rv)).Nodup := own_nodup hk
      rw [eo] at this
      rw [eo2]
      have h1 := List.nodup_append.mp this
      have h2 := List.nodup_append.mp h1.1
      exact List.nodup_append.mpr ⟨h2.1, h1.2.1, fun a ha b hb ↦ h1.2.2 a (List.mem_append_left _ ha) b hb⟩
    have k2' := k2.sub hin hnd
    have s2 : Stay X.c _ (recBlocks u v gv rv ++ X.rest) st.data st2.data := (s1.sub sub1).trans ((Stay.after a2).sub fun b h ↦ hin b (by simp only [Ctx.rest, List.mem_append] at h ⊢; tauto)) fun _ h ↦ h
    have a2s := Stay.after a2
    have w := fun {o x : Nat} (ho : o ∈ [1488, 1496, 1504, 640, 648, 656]) (h : FW X.c st1.data o x) ↦ a2s.word (os := [1488, 1496, 1504, 640, 648, 656]) rfl ho h
    have q := fun {r x} (hc : calleeSaved r = true) (h : reg st1.data r = x) ↦ (a2.regs r hc).trans h
    have B2 := C.parts.bld.step G s2 k2' (fun b h ↦ List.mem_append_right _ h) a2.reach
    refine form_walk (A := freedT) (vs := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, reg X.c.m0 .r8, X.P.tables]) (rs := []) (bs := []) G k2' B2.body.rbp wFreed rfl trivial trivial (a2.pc.trans hl.2.2.2) rfl ⟨q rfl r1, q rfl r2, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl
      ⟨trivial, trivial⟩ a2.reach ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, trivial⟩
    obtain ⟨z1, z2, -⟩ := leaf_regs hl3 (l := [(.r14, .var 30), (.r15, .var 31)]) (by decide +kernel)
    have y := fun {o x : Nat} (ho : o ∈ [1488, 1496, 1504, 640, 648, 656]) (h : FW X.c st2.data o x) ↦ s3.word (os := [1488, 1496, 1504, 640, 648, 656]) rfl ho h
    have s3' : Stay X.c _ (recBlocks u v gv rv ++ X.rest) st.data st3.data := s2.trans (s3.sub fun b h ↦ by simp only [Ctx.rest, List.mem_append] at h ⊢; tauto) fun _ h ↦ h
    exact .done _ ⟨σ2, key hl3.2.2 s3' k3 hr3 (by decide +kernel) (by decide +kernel) ⟨y (by decide) (w (by decide) w1), y (by decide) (w (by decide) w2), y (by decide) (w (by decide) w3)⟩ ⟨y (by decide) (w (by decide) w4), y (by decide) (w (by decide) w5), y (by decide) (w (by decide) w6)⟩ z1 z2⟩

/-- The constant one. -/
abbrev oneL : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"

theorem summand_eq (ha : gs = groupLoop X.n (edgesOf X.t.prods).length (edgesOf X.t.prods)) : Summand.new (ProverAsm.Contract.Bus.toForm X.t) = ⟨X.t.constant, linOf X.t.coeffs, gs, X.used gs⟩ := by
  subst ha
  exact summand_new_eq (ProverAsm.Contract.Bus.toForm X.t)

/-- The model's table `i`. -/
theorem table_eq (G : Good X) : ∃ h : X.i < (driver0 X.c.a).tables.length, (driver0 X.c.a).tables[X.i] = ⟨X.t.tau, 1, Summand.new (ProverAsm.Contract.Bus.toForm X.t), X.t.cols.map List.toArray, none, none⟩ := by
  have h : X.i < X.c.a.ts.length := by rw [G.he.pre.2.2.2.2.2.1]; exact G.lt
  refine ⟨by simp only [driver0, initTables, List.length_map]; exact h, ?_⟩
  simp only [driver0, initTables, List.getElem_map, ProverAsm.Contract.Bus.toInput, Ctx.t, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- What the record's turn comes to. -/
def NextTable (X : Ctx) (st : MachineState) : Prop :=
  At X.k 84 (fun m ↦ ∃ σ' P, FormCut X.c (X.i + 1) σ' X.lines P X.pv m) st ∨ At X.k 1180 (fun m ↦ ∃ σ' P, FormsCut X.c σ' X.lines P X.pv m) st

/-- **The form in memory**, from its words and its blocks. -/
theorem form_at {d : DataMem} {q : BitVec 64} (G : Good X) (hU : ∀ x ∈ usedCols (linOf X.t.coeffs) gs, x < 2 ^ 52) (hs : rv.length = gs.length) (hL1 : Buf d v 4 linR (linOf X.t.coeffs)) (hg1 : Buf d gv 4 grpR (gs.zip rv))
    (hr1 : ∀ i (h : i < gs.length), Buf d (rv.getD i default) 4 linR gs[i].2) (hu1 : Buf d u 1 oneR (X.used gs)) (w0 : ProverAsm.Runtime.WordAt d q 8 v.cap.toNat) (w8 : ProverAsm.Runtime.WordAt d (off q 8) 8 v.ptr.toNat)
    (w16 : ProverAsm.Runtime.WordAt d (off q 16) 8 (BitVec.ofNat 64 (linOf X.t.coeffs).length).toNat) (w24 : ProverAsm.Runtime.WordAt d (off q 24) 8 gv.cap.toNat) (w32 : ProverAsm.Runtime.WordAt d (off q 32) 8 gv.ptr.toNat)
    (w40 : ProverAsm.Runtime.WordAt d (off q 40) 8 (BitVec.ofNat 64 gs.length).toNat) (w48 : ProverAsm.Runtime.WordAt d (off q 48) 8 u.cap.toNat) (w56 : ProverAsm.Runtime.WordAt d (off q 56) 8 u.ptr.toNat) (w64 : ProverAsm.Runtime.WordAt d (off q 64) 8 (BitVec.ofNat 64 (X.used gs).length).toNat)
    (w72 : ProverAsm.Runtime.WordAt d (off q 72) 8 (limb X.t.constant 0).toNat) (w80 : ProverAsm.Runtime.WordAt d (off q 80) 8 (limb X.t.constant 1).toNat) (w88 : ProverAsm.Runtime.WordAt d (off q 88) 8 (limb X.t.constant 2).toNat) :
    FormAt d q (bufsOf u v gv rv) ⟨X.t.constant, linOf X.t.coeffs, gs, X.used gs⟩ := by
  have hn := G.sizes.2.2.1
  have hzl : (gs.zip rv).length = gs.length := by rw [List.length_zip, hs, Nat.min_self]
  have l1 := hL1.size
  have l2 := hg1.size
  have l3 := hu1.size
  have l4 := hg1.le
  have l5 := hu1.le
  have l6 := hL1.le
  rw [ofNat_word (by omega)] at w16 w40 w64
  have hgc : ∀ i (h : i < gs.length), gs[i].1 < 2 ^ 52 ∧ ∀ y ∈ gs[i].2, y.1 < 2 ^ 52 := fun i hi ↦ by
    have hm : ∀ x ∈ gs[i].1 :: gs[i].2.map (·.1), x < 2 ^ 52 := fun x hx ↦ hU x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨gs[i], List.getElem_mem hi, hx⟩))
    exact ⟨hm _ List.mem_cons_self, fun y hy ↦ hm _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨y, hy, rfl⟩))⟩
  have e : ∀ {a b x y : Nat}, a + b = x → ProverAsm.Runtime.WordAt d (off q x) 8 y → ProverAsm.Runtime.WordAt d (off (off q a) b) 8 y := fun h w ↦ by rw [off_off, h]; exact w
  have f1 : BufAt d q (v.ptr, v.cap.toNat) (linOf X.t.coeffs).length := bufAt_of hL1 (by omega) w0 w8 w16 rfl
  have f2 : BufAt d (off q 24) (gv.ptr, gv.cap.toNat) gs.length := bufAt_of hg1 (by omega) w24 (e rfl w32) (e rfl w40) hzl.symm
  have f3 : BufAt d (off q 48) (u.ptr, u.cap.toNat) (X.used gs).length := bufAt_of hu1 (by omega) w48 (e rfl w56) (e rfl w64) rfl
  have f4 := linAt_of_ws hL1.ws fun x hx ↦ (linOf_lt x hx).trans (by show X.n < _; omega)
  have f5 := ws_usize hu1 fun x hx ↦ (hU x (List.mem_mergeSort.mp (mem_dedup hx))).trans (by decide)
  refine ⟨⟨f1, f4⟩, ⟨f2, by show (rv.map _).length = _; rw [List.length_map]; exact hs⟩, fun g hg ↦ ?_, ⟨f3, f5⟩, ?_⟩
  · have hz : g < (gs.zip rv).length := by rw [hzl]; exact hg
    have hgr : g < rv.length := by rw [hs]; exact hg
    have k := fun j hj ↦ hg1.ws.get (i := g) (j := j) hz hj
    have hR := hr1 g hg
    have ez : (gs.zip rv)[g] = (gs[g], rv.getD g default) := by rw [List.getElem_zip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hgr]; rfl
    rw [ez] at k
    have er : (bufsOf u v gv rv).rights.getD g default = ((rv.getD g default).ptr, (rv.getD g default).cap.toNat) := by
      show (rv.map _).getD g default = _
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hgr]; rfl
    have l7 := hR.size
    have l8 := hR.le
    have hc := hgc g hg
    have k0 := k 0 (by decide)
    have k1 := k 1 (by decide)
    have k2 := k 2 (by decide)
    have k3 := k 3 (by decide)
    have hc1 := hc.1
    have b2 : gs[g].2.length < 2 ^ 64 := by omega
    have b0 : gs[g].1 < 2 ^ 64 := by omega
    have hl2 : (grpR (gs[g], rv.getD g default) 3).toNat = gs[g].2.length := ofNat_word b2
    have hl0 : (grpR (gs[g], rv.getD g default) 0).toNat = gs[g].1 := ofNat_word b0
    rw [hl0] at k0
    rw [hl2] at k3
    have f6 : BufAt d (off gv.ptr (32 * g + 8)) ((rv.getD g default).ptr, (rv.getD g default).cap.toNat) gs[g].2.length := bufAt_of hR (by omega) k1 (by rw [off_off]; exact k2) (by rw [off_off]; exact k3) rfl
    rw [er]
    exact ⟨usizeAt_of_wordAt k0 b0, f6, linAt_of_ws hR.ws fun x hx ↦ (hc.2 x hx).trans (by decide)⟩
  · exact limbs_at w72 (by rw [show off q 72 + BitVec.ofNat 64 8 = off q 80 from off_off ..]; exact w80) (by rw [show off q 72 + BitVec.ofNat 64 16 = off q 88 from off_off ..]; exact w88)

/-- **The record is written** (50 to 84 or 1180). -/
theorem record_turn (G : Good X) (ha : gs = groupLoop X.n (edgesOf X.t.prods).length (edgesOf X.t.prods)) (C : Built X σ' u v gv rv gs (X.used gs) st) : Eventually (step1 Host.exe) (NextTable X) st := by
  have hk := C.bld.kept G
  have B := C.bld.base
  have hi := G.lt
  have hU := cols_lt G ha
  have hN := lin_lt G
  obtain ⟨-, hn0, hn, -⟩ := G.sizes
  obtain ⟨sin, qin⟩ := G.recd_seen hk
  obtain ⟨-, -, i3, ⟨i4, i5, -⟩, i6⟩ := G.at
  have hc0 := G.he.const G.H hk (l := oneL) (o := 0) (v := 1#64) (by decide +kernel)
  have hc1 := G.he.const G.H hk (l := oneL) (o := 8) (v := 0#64) (by decide +kernel)
  obtain ⟨n1, hn1, hm1⟩ := hc1.2
  have sone := G.he.const_seen G.H hk hm1 hn1 (by decide)
  have tm : (X.P.tables, 1344) ∈ X.P.tabs := .head _
  have tin : (X.P.tables, 1344) ∈ X.own (recBlocks u v gv rv) := List.mem_append_left _ (List.mem_append_right _ tm)
  have eo : X.own (recBlocks u v gv rv) = recBlocks u v gv rv ++ [(X.P.tables, 1344)] ++ (X.P.bufs.flatMap TableBufs.blocks ++ X.pv.block 1) := by
    show recBlocks u v gv rv ++ ((X.P.tables, 1344) :: X.P.bufs.flatMap TableBufs.blocks) ++ X.pv.block 1 = _
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hnb := not_mid hk eo (List.mem_singleton_self _)
  have sub1 : ∀ b ∈ recBlocks u v gv rv ++ (X.P.bufs.flatMap TableBufs.blocks ++ X.pv.block 1), b ∈ X.own (recBlocks u v gv rv) := fun b h ↦ eo ▸ others_sub b h
  have htw := (own_live hk tin).2.1
  have ap1 : Apart (off X.P.tables (224 * X.i)) 224 X.recd 96 := by
    have h := G.he.ro_own G.H hk G.recd_region (show 0 < 576 by decide) tin
    have h2 := apart_sub (a := 96 * X.i) (k := 96) (a' := 224 * X.i) (k' := 224) h (G.he.ro_seen G.H hk G.recd_region (show 0 < 576 by decide)).1.noWrap htw (by show _ ≤ 6 * 96; omega) (by show _ ≤ 1344; omega) (by decide) (by decide)
    exact h2.symm
  have ap2 : Apart (off X.P.tables (224 * X.i)) 224 (addrOf oneL) 16 := by
    have h := G.he.ro_own G.H hk hm1 (by simp only; omega) tin
    have h2 := apart_sub (a := 0) (k := 16) (a' := 224 * X.i) (k' := 224) h (G.he.ro_seen G.H hk hm1 (by simp only; omega)).1.noWrap htw (by simp only; omega) (by show _ ≤ 1344; omega) (by decide) (by decide)
    rw [off_zero] at h2
    exact h2.symm
  have rw8 := fun {o x : Nat} (h : UsizeAt X.c.m0.dmem (off X.recd o) x) (ho : o + 8 ≤ 96) ↦ G.recd_word hk h ho
  have cw : ∀ j < 3, ByteWord st.data.dmem (X.recd + BitVec.ofNat 64 (48 + 8 * j)) 8 (limb X.t.constant j) := fun j hj ↦ by
    obtain ⟨h0, h1, h2⟩ := words_of_bytes i3
    have e : ∀ o, off X.recd 48 + BitVec.ofNat 64 o = off X.recd (48 + o) := fun o ↦ off_off ..
    rw [e] at h1 h2
    refine .of (word_same (p := off X.recd (48 + 8 * j)) ?_ (qin.part _ 8 (by omega))) rfl
    interval_cases j
    exacts [h0, h1, h2]
  refine form_walk (A := recT) (vs := [off X.P.tables (224 * X.i), X.recd, addrOf oneL, X.P.tables, BitVec.ofNat 64 X.i, v.cap, v.ptr, BitVec.ofNat 64 (linOf X.t.coeffs).length, BitVec.ofNat 64 gs.length, gv.cap, gv.ptr, reg X.c.m0 .r8, 0, u.cap, u.ptr, BitVec.ofNat 64 (X.used gs).length, BitVec.ofNat 64 X.t.tau,
      X.b.slice, BitVec.ofNat 64 X.t.cols.length, limb X.t.constant 0, limb X.t.constant 1, limb X.t.constant 2]) (rs := [(off X.P.tables (224 * X.i), 224), (X.recd, 96), (addrOf oneL, 16)]) (bs := [(1488, 16), (640, 16)]) G hk C.bld.body.rbp wRec rfl
    ⟨win_seen G hk tin (by show _ ≤ 1344; omega) (by decide), sin, sone, trivial⟩ ⟨⟨.inr ap1, .inr ap2, trivial⟩, ⟨.inl rfl, trivial⟩, trivial, trivial⟩ C.pc rfl ⟨C.r14, C.r15, trivial⟩
    ⟨frame_in G.H rfl (.of B.inp (congrArg BitVec.toNat (add_ofInt_zero _))), frame_in G.H rfl (.ofNat B.idx), frame_in G.H rfl (.of C.lin.cap rfl), frame_in G.H rfl (.of C.lin.ptr rfl), frame_in G.H rfl (.ofNat C.lin.len), frame_in G.H rfl (.ofNat C.gw.2.2), frame_in G.H rfl (.of C.gw.1 rfl),
      frame_in G.H rfl (.of C.gw.2.1 rfl), frame_in G.H rfl (.of C.uw.1 rfl), frame_in G.H rfl (.of C.uw.2.1 rfl), frame_in G.H rfl (.ofNat C.uw.2.2), frame_in G.H rfl (.ofNat B.tau), ?_, rw8 i5 (by decide), cw 0 (by decide), cw 1 (by decide), cw 2 (by decide), hc0.1, hc1.1, trivial⟩
    ⟨rfl, trivial⟩ ⟨by ev; rw [← BitVec.ofNat_mul]; exact off_congr (by omega), trivial⟩ (fun _ h ↦ by cases h) rfl (by decide +kernel) ⟨trivial, trivial, trivial⟩ C.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inr ⟨1, 0, 224, (X.P.tables, 1344), 224 * X.i, 224, by decide +kernel, tin, rfl, by show _ ≤ 1344; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩,
      ⟨8, [], depth X.c.m0, by omega, .inr ⟨1, 0, 224, (X.P.tables, 1344), 224 * X.i, 224, by decide +kernel, tin, rfl, by show _ ≤ 1344; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩, trivial⟩
  · have := rw8 i4 (by decide)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, -⟩ := leaf_regs hl (l := [(.rdx, .bin .add .W64 (.var 23) (.lit 1)), (.r14, .var 30)]) (by decide +kernel)
    obtain ⟨w0, w56, w64, w72, w80, w88, w96, w104, w112, w120, w128, w136, w144, w152, w176, w184, w192, w200, w208, w216, -⟩ := leaf_words hl (r := 1) (l := recordW) (by decide +kernel) (b := off X.P.tables (224 * X.i)) (n := 224) rfl
    ev at c1 r1 r2 w0 w56 w64 w72 w80 w88 w96 w104 w112 w120 w128 w136 w144 w152 w176 w184 w192 w200 w208 w216
    have s2 := s1 _ sub1 hnb
    have sb : ∀ {b}, b ∈ recBlocks u v gv rv → Same st.data.dmem st1.data.dmem b.1 b.2 := fun h ↦ s2.blocks.same (List.mem_append_left _ h) le_rfl
    have hL1 : Buf st1.data.dmem v 4 linR (linOf X.t.coeffs) := C.lin.buf.same fun b h ↦ sb (by simp only [recBlocks, List.mem_append]; tauto)
    have hg1 : Buf st1.data.dmem gv 4 grpR (gs.zip rv) := C.gbuf.same fun b h ↦ sb (by simp only [recBlocks, List.mem_append]; tauto)
    have hu1 : Buf st1.data.dmem u 1 oneR (X.used gs) := C.ubuf.same fun b h ↦ sb (by simp only [recBlocks, List.mem_append]; tauto)
    have hr1' : ∀ i (h : i < gs.length), Buf st1.data.dmem (rv.getD i default) 4 linR gs[i].2 := fun i hi ↦ (C.rights i hi).same fun b h ↦ sb (by
      have h2 : i < rv.length := by rw [C.same]; exact hi
      have h3 : rv.getD i default ∈ rv := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; exact List.getElem_mem h2
      have := (List.mem_flatMap (f := (·.block 32))).mpr ⟨_, h3, h⟩
      simp only [recBlocks, List.mem_append]; tauto)
    generalize hp : off X.P.tables (224 * X.i) = p at *
    have hform : FormAt st1.data.dmem (off p 56) (bufsOf u v gv rv) ⟨X.t.constant, linOf X.t.coeffs, gs, X.used gs⟩ := by
      have e : ∀ {b x y : Nat}, 56 + b = x → ProverAsm.Runtime.WordAt st1.data.dmem (off p x) 8 y → ProverAsm.Runtime.WordAt st1.data.dmem (off (off p 56) b) 8 y := fun h w ↦ by rw [off_off, h]; exact w
      exact form_at G hU C.same hL1 hg1 hr1' hu1 w56 (e rfl w64) (e rfl w72) (e rfl w80) (e rfl w88) (e rfl w96) (e rfl w104) (e rfl w112) (e rfl w120) (e rfl w128) (e rfl w136) (e rfl w144)
    obtain ⟨ht, et⟩ := table_eq G
    have hT : TableAt st1.data.dmem p (bufsOf u v gv rv) X.b.slice 0 (driver0 X.c.a).tables[X.i] := by
      rw [et, summand_eq ha]
      refine ⟨usizeAt_of_wordAt (by rwa [off_zero] at w0) (by decide), hform, usizeAt_of_wordAt w152 (by decide), ⟨usizeAt_of_wordAt w176 (BitVec.isLt _), ?_⟩, ?_, w200, ?_, ?_⟩
      · have h := i5.1
        rw [ofNat_word h] at w184
        show UsizeAt _ _ (X.t.cols.map List.toArray).length
        rw [List.length_map]
        exact usizeAt_of_wordAt w184 h
      · rw [ofNat_word i6.1] at w192
        exact usizeAt_of_wordAt w192 i6.1
      · rw [show off p 200 + 8#64 = off p 208 from off_off ..]; exact w208
      · rw [show off p 200 + 16#64 = off p 216 from off_off ..]; exact w216
    have hb0 := B.tables.1
    have hlb : X.P.bufs.length = X.i := by rw [hb0, List.length_take]; omega
    have h6 : (driver0 X.c.a).tables.length = 6 := by simp only [driver0, initTables, List.length_map]; exact G.he.pre.2.2.2.2.2.1
    let P' : Ptrs := { X.P with bufs := X.P.bufs ++ [bufsOf u v gv rv] }
    have hTs : TablesAt st1.data.dmem P'.tables X.c.a P'.bufs (fun _ ↦ 0) ((driver0 X.c.a).tables.take (X.i + 1)) := by
      refine ⟨by show (X.P.bufs ++ [_]).length = _; rw [List.length_append, hlb, List.length_take]; simp only [List.length_singleton]; omega, fun j hj ↦ ?_⟩
      rw [List.length_take] at hj
      rw [List.getElem_take]
      by_cases hji : j < X.i
      · have hj1 : j < ((driver0 X.c.a).tables.take X.i).length := by rw [List.length_take]; omega
        have h := B.tables.2 j hj1
        rw [List.getElem_take] at h
        have eb : P'.bufs.getD j default = X.P.bufs.getD j default := by
          show (X.P.bufs ++ [_]).getD j default = _
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
        rw [eb]
        refine h.keep (fun t ht ↦ ?_) fun r hr ↦ s2.blocks.same (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, ?_, hr⟩))) le_rfl
        · have h := q1 (224 * j + t) (by show _ < 1344; have : t < 224 := ht; omega) (by have : t < 224 := ht; omega)
          have e : ∀ x : BitVec 64, off x (224 * j + t) = off x (tableBytes * j) + BitVec.ofNat 64 t := fun x ↦ (off_off ..).symm
          simp only at h
          rwa [e] at h
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem _
      · obtain rfl : j = X.i := by omega
        have eb : P'.bufs.getD X.i default = bufsOf u v gv rv := by
          show (X.P.bufs ++ [_]).getD X.i default = _
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlb, Nat.sub_self]; rfl
        rw [eb]
        exact hp ▸ hT
    have k2 : KeptC X.c (depth X.c.m0) σ' X.lines (P'.tabs ++ X.pv.block 1) st1.data := by
      refine k1.perm (List.perm_iff_count.mpr fun a ↦ ?_)
      have h := (bufs_blocks u v gv rv).count_eq a
      show ((X.P.tables, 6 * tableBytes) :: (X.P.bufs ++ [bufsOf u v gv rv]).flatMap TableBufs.blocks ++ X.pv.block 1).count a = (recBlocks u v gv rv ++ ((X.P.tables, 6 * tableBytes) :: X.P.bufs.flatMap TableBufs.blocks) ++ X.pv.block 1).count a
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.count_append, List.count_cons, h]
      omega
    have hB : Body X.c σ' X.lines P'.tabs X.c.a.ps.sponge [] X.pv st1.data := C.bld.body.stay G.he G.H s2 k2 fun b h ↦ List.mem_append_right _ (List.mem_append_right _ h)
    have w := fun {o x : Nat} (ho : o ∈ baseOs) (h : FW X.c st.data o x) ↦ s2.word (os := baseOs) rfl ho h
    have W0 : Words0 X.c st1.data := ⟨w (by decide) B.words0.n, w (by decide) B.words0.ps, w (by decide) B.words0.out⟩
    have WZ : WordsZ X.c st1.data := ⟨w (by decide) B.zeta.ptr, w (by decide) B.zeta.len⟩
    rw [← BitVec.ofNat_add] at c1 r1
    rw [num_eq (by omega) (by decide)] at c1
  · refine .done _ (.inr ⟨hl.2.2, σ', P', hB, r2, W0, WZ, ⟨w (by decide) B.buf.1, w (by decide) B.buf.2.1⟩, ?_⟩)
    rwa [List.take_of_length_le (by omega)] at hTs
  · exact .done _ (.inl ⟨hl.2.2, σ', P', by omega, hB, r1, W0, WZ, ⟨w (by decide) B.buf.1, w (by decide) B.buf.2.1, w (by decide) B.buf.2.2⟩, w (by decide) B.inputs, fun j hj ↦ w (by interval_cases j <;> decide) (B.four j hj), fun j hj ↦ w (by interval_cases j <;> decide) (B.sign j hj),
      fun j hj ↦ w (by interval_cases j <;> decide) (B.eight j hj), hTs⟩)

/-- **The end of a turn** (969 to 84 or 1180). -/
public theorem record_part (G : Good X) (F : Callees X Sm Sr) (C : UsedDone X v e st) : Eventually (step1 Host.exe) (fun st' ↦ At X.k 84 (fun m ↦ ∃ σ' P, FormCut X.c (X.i + 1) σ' X.lines P X.pv m) st' ∨ At X.k 1180 (fun m ↦ ∃ σ' P, FormsCut X.c σ' X.lines P X.pv m) st') st := by
  obtain ⟨_, _, _, _, _, C, ha⟩ := C
  exact (move_turn G F C).bind fun _ ⟨_, C1⟩ ↦ record_turn G ha C1

#guard_axioms record_part

end

end

end ProverAsm.Bus.X64.Table.Prove.Form
