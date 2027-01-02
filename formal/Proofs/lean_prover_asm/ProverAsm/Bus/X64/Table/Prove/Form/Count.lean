module

public import ProverAsm.Bus.X64.Table.Prove.Form.Keep
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Bus.X64.Table.Prove.Form.GroupWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.GroupWalks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A turn of the groups: the edges at each column (340 to 407)

`Grp` is what the whole turn keeps, `TurnCut` its head. `count_part`: from there to `Counted`, where the buffer of `n` words has the number of edges at each column.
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

instance : Inhabited VecHdr := ⟨⟨0, 8⟩⟩

/-- The words of a group's record: the left factor, then the `Vec` of the right one. -/
def grpR (x : (Nat × Lin) × VecHdr) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 x.1.1
  | 1 => x.2.cap
  | 2 => x.2.ptr
  | _ => BitVec.ofNat 64 x.1.2.length

/-- **The groups `gs`** in the `Vec` `gv` at 1152, their right factors in the buffers `rv`. -/
structure GroupsAt [Kraken.Labels] (X : Ctx) (gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (m : MachineData) : Prop where
  hdr : HdrAt X m 1152 gv
  len : FW X.c m 1168 gs.length
  same : rv.length = gs.length
  buf : Buf m.dmem gv 4 grpR (gs.zip rv)
  rights : ∀ i (h : i < gs.length), Buf m.dmem (rv.getD i default) 4 linR gs[i].2

/-- The blocks of the form so far, but for those of a turn. -/
abbrev grpBlocks (v e gv : VecHdr) (rv : List VecHdr) : List (BitVec 64 × Nat) := v.block 32 ++ (e.block 40 ++ (gv.block 32 ++ rv.flatMap (·.block 32)))

/-- **What a turn keeps**: the linear part, the edges' buffer, the groups, the words that are made from the number of columns. `tmp` are the turn's own blocks. -/
structure Grp [Host] (X : Ctx) (tmp : List (BitVec 64 × Nat)) (σ' : RtState) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (st : MachineState) : Prop where
  bld : Bld X σ' (tmp ++ grpBlocks v e gv rv) st
  lin : LinHeld X v st.data
  hdr : HdrAt X st.data 1536 e
  groups : GroupsAt X gv rv gs st.data
  n1 : FW X.c st.data 160 (BitVec.ofNat 64 (X.n - 1)).toNat
  n2 : FW X.c st.data 1120 (BitVec.ofNat 64 X.n + BitVec.ofNat 64 18446744073709551614).toNat
  n8 : FW X.c st.data 1312 (BitVec.ofNat 64 ((X.n - 1) / 8 * 8)).toNat ∧ FW X.c st.data 152 (BitVec.ofNat 64 ((X.n - 1) / 8 * 8 + 1)).toNat

/-- **The edges `es` are left, the groups `gs` are built**: with the groups of these edges they are the model's. -/
structure Left (X : Ctx) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) : Prop where
  all : gs ++ groupLoop X.n es.length es = groupLoop X.n (edgesOf X.t.prods).length (edgesOf X.t.prods)
  cols : ∀ x ∈ es, x.1 < X.n ∧ x.2.1 < X.n
  few : gs.length + es.length < 2 ^ 32

/-- **The head of a turn** (378). -/
structure TurnCut [Host] (X : Ctx) (σ' : RtState) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 378)
  grp : Grp X [] σ' v e gv rv gs st
  left : Left X gs es
  some : es ≠ []
  buf : Buf st.data.dmem e 5 edgeR es
  r15 : reg st.data .r15 = BitVec.ofNat 64 es.length
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.n
  r12 : reg st.data .r12 = BitVec.ofNat 64 gs.length

/-- **The counts** of the edges `es` at the columns, in the block at `p`. -/
structure CountsAt [Kraken.Labels] (X : Ctx) (p : BitVec 64) (es : List (Nat × Nat × E)) (m : MachineData) : Prop where
  ptr : FW X.c m 192 p.toNat
  ws : Ws m.dmem p (fun c ↦ BitVec.ofNat 64 (degrees es c)) X.n

/-- **The edges are counted** (407). -/
structure Counted [Host] (X : Ctx) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 407)
  grp : Grp X [(p, 8 * X.n)] σ' v e gv rv gs st
  left : Left X gs es
  some : es ≠ []
  buf : Buf st.data.dmem e 5 edgeR es
  cnt : CountsAt X p es st.data
  e224 : FW X.c st.data 224 e.ptr.toNat
  r15 : reg st.data .r15 = BitVec.ofNat 64 es.length
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.n
  r12 : reg st.data .r12 = BitVec.ofNat 64 gs.length

/-- The offsets that `Grp` reads. -/
def grpOs : List Nat := [1408, 544, 96, 1536, 1544, 1152, 1160, 1168, 160, 1120, 1312, 152]

end

/-- **Before edge `k` is counted** (391). -/
structure CountCut [Host] (X : Ctx) (k : Nat) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 391)
  grp : Grp X [(p, 8 * X.n)] σ' v e gv rv gs st
  buf : Buf st.data.dmem e 5 edgeR es
  cnt : CountsAt X p (es.take k) st.data
  e224 : FW X.c st.data 224 e.ptr.toNat
  lt : k < es.length
  rdx : reg st.data .rdx = off e.ptr (40 * k)
  rcx : reg st.data .rcx = off e.ptr (40 * es.length)
  r15 : reg st.data .r15 = BitVec.ofNat 64 es.length
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.n
  r12 : reg st.data .r12 = BitVec.ofNat 64 gs.length

section
variable [Host] {X : Ctx} {σ' σ'' : RtState} {st st' : MachineState} {v e gv : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {es : List (Nat × Nat × E)} {tmp tmp' bs : List (BitVec 64 × Nat)} {k Sm Sr : Nat} {m m' : MachineData} {L : List (Nat × Nat)}
  {p : BitVec 64}

public theorem GroupsAt.stay (h : GroupsAt X gv rv gs m) (s : Stay X.c L bs m m') (hb : ∀ b ∈ gv.block 32 ++ rv.flatMap (·.block 32), b ∈ bs) (hc : clearAll L [1152, 1160, 1168] = true) : GroupsAt X gv rv gs m' :=
  ⟨⟨s.word hc (by decide) h.hdr.1, s.word hc (by decide) h.hdr.2⟩, s.word hc (by decide) h.len, h.same, h.buf.same fun b hx ↦ s.blocks.same (hb b (List.mem_append_left _ hx)) le_rfl, fun i hi ↦ (h.rights i hi).same fun b hx ↦ s.blocks.same (hb b (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨rv.getD i default, by
      have : i < rv.length := by rw [h.same]; exact hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
      exact List.getElem_mem this, hx⟩))) le_rfl⟩

public theorem clear_sub {os os' : List Nat} (h : clearAll L os = true) (hs : (os'.all fun o ↦ os.contains o) = true) : clearAll L os' = true :=
  List.all_eq_true.mpr fun o ho ↦ List.all_eq_true.mp h o (List.contains_iff_mem.mp (List.all_eq_true.mp hs o ho))

/-- **What a turn keeps, across a step** that leaves all blocks but those of the turn and the edges. -/
public theorem Grp.step (G : Good X) (g : Grp X tmp σ' v e gv rv gs st) (s : Stay X.c L bs st.data st'.data) (hk : KeptC X.c (depth X.c.m0) σ'' X.lines (tmp' ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) st'.data)
    (hb : ∀ b ∈ v.block 32 ++ (gv.block 32 ++ rv.flatMap (·.block 32)) ++ X.rest, b ∈ bs) (hr : Reaches X.s0 st') (h1 : clearAll L baseOs = true := by decide +kernel) (h2 : clearAll L grpOs = true := by decide +kernel) : Grp X tmp' σ'' v e gv rv gs st' := by
  have w := fun {o u : Nat} (ho : o ∈ grpOs) (h : FW X.c st.data o u) ↦ s.word h2 ho h
  exact ⟨g.bld.step G s hk (fun b h ↦ hb b (List.mem_append_right _ h)) hr h1, g.lin.stay s (fun b h ↦ hb b (List.mem_append_left _ (List.mem_append_left _ h))) (clear_sub h2 rfl), ⟨w (by decide) g.hdr.1, w (by decide) g.hdr.2⟩,
    g.groups.stay s (fun b h ↦ hb b (List.mem_append_left _ (List.mem_append_right _ h))) (clear_sub h2 rfl), w (by decide) g.n1, w (by decide) g.n2, w (by decide) g.n8.1, w (by decide) g.n8.2⟩

/-- The held blocks that a turn keeps are held. -/
public theorem grp_sub : ∀ b ∈ v.block 32 ++ (gv.block 32 ++ rv.flatMap (·.block 32)) ++ X.rest, b ∈ tmp ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := fun b h ↦ by
  simp only [grpBlocks, Ctx.rest, List.mem_append] at h ⊢
  tauto

public theorem edge_sub : ∀ b ∈ e.block 40, b ∈ tmp ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := fun b h ↦ by
  simp only [grpBlocks, List.mem_append] at h ⊢
  tauto

public theorem Left.small (h : Left X gs es) : es.length < 2 ^ 32 ∧ gs.length < 2 ^ 32 := by have := h.few; omega

section
variable (G : Good X)
include G

/-- **The loop of the groups starts** (340). -/
public theorem group_start_turn (C : GroupStart X σ' v e st) : Eventually (step1 Host.exe) (TurnCut X σ' v e ⟨0, 8⟩ [] [] (edgesOf X.t.prods)) st := by
  obtain ⟨hpc, B, hL, hE, hb, ⟨hg, hg2⟩, hs, h15, hbx⟩ := C
  have hk := B.kept G
  obtain ⟨-, hn0, hn, -⟩ := G.sizes
  have hne : ¬BitVec.ofNat 64 X.n = BitVec.ofNat 64 0 := fun h ↦ by have := (num_eq (by omega) (by omega)).mp h; omega
  have hA := all_facts G
  have hel : ∀ x ∈ edgesOf X.t.prods, x ∈ X.all := fun x hx ↦ (List.mem_filter.mp (by rwa [edgesOf_eq] at hx)).1
  have hlen : (edgesOf X.t.prods).length < 2 ^ 32 := by rw [edgesOf_eq]; exact (List.length_filter_le _ _).trans_lt hA.2
  refine form_walk (A := grp0T) (vs := [0, BitVec.ofNat 64 (edgesOf X.t.prods).length, BitVec.ofNat 64 X.n]) (rs := []) (bs := [])
    G hk B.body.rbp wGrp0 rfl trivial trivial hpc rfl ⟨h15, hbx, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ B.reach
    ⟨⟨8, [(536, 537)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [(536, 537), (160, 168), (1120, 1128), (1312, 1320), (152, 160)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [ofNat_word (by omega), show (1#64).toNat = 1 from rfl] at c1
  · omega
  · obtain ⟨r1, r2, r3, -⟩ := leaf_regs hl (l := [(.r15, .var 20), (.rbx, .var 21), (.r12, .lit 0)]) (by decide +kernel)
    obtain ⟨w1, w2, w3, w4, -⟩ := leaf_fws G.H rfl hl (l := [(160, .bin .sub .W64 (.var 21) (.lit 1)), (1120, .bin .add .W64 (.var 21) (.lit 18446744073709551614)), (1312, .bin .and .W64 (.bin .sub .W64 (.var 21) (.lit 1)) (.lit 18446744073709551608)),
      (152, .bin .add .W64 (.bin .and .W64 (.bin .sub .W64 (.var 21) (.lit 1)) (.lit 18446744073709551608)) (.lit 1))]) (by decide +kernel)
    ev at w1 w2 w3 w4
    have e1 : BitVec.ofNat 64 X.n - BitVec.ofNat 64 1 = BitVec.ofNat 64 (X.n - 1) := num_sub (by omega) (by omega)
    have e2 : BitVec.ofNat 64 (X.n - 1) &&& BitVec.ofNat 64 18446744073709551608 = BitVec.ofNat 64 ((X.n - 1) / 8 * 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [and_mask (i := 3) (j := 64) (by decide) (by decide) (BitVec.isLt _), ofNat_word (by omega), ofNat_word (by omega)]
      rfl
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, e1] at w1 w3 w4
    rw [show (18446744073709551608#64 : BitVec 64) = BitVec.ofNat 64 18446744073709551608 from rfl, e2] at w3 w4
    rw [← BitVec.ofNat_add] at w4
    have hb' : ∀ b ∈ v.block 32 ++ e.block 40, b ∈ v.block 32 ++ e.block 40 ++ X.P.tabs ++ X.pv.block 1 := fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)
    have eo : v.block 32 ++ e.block 40 = [] ++ grpBlocks v e ⟨0, 8⟩ [] := by rw [grpBlocks, show (⟨0, 8⟩ : VecHdr).block 32 = [] from rfl, List.nil_append]; simp
    refine .done _ ⟨hl.2.2, ⟨eo ▸ B.step G s1 k1 rest_sub hr1, hL.stay s1 fun _ h ↦ hb' _ (List.mem_append_left _ h), hE.stay s1, ⟨hg.stay s1, s1.word (os := [1168]) (by decide +kernel) (.head _) hg2, rfl, .nil rfl rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩,
      w1, w2, w3, w4⟩, ⟨List.nil_append _, fun x hx ↦ hA.1 x (hel x hx), by rw [List.length_nil, Nat.zero_add]; exact hlen⟩, hs, hb.same fun b h ↦ s1.blocks.same (hb' _ (List.mem_append_right _ h)) le_rfl, r1, r2, r3⟩

omit [Host] G in
theorem deg_succ (hk : k < es.length) : degrees (es.take (k + 1)) = fun c ↦ degrees (es.take k) c + (if c = es[k].1 then 1 else 0) + (if c = es[k].2.1 ∧ es[k].1 ≠ es[k].2.1 then 1 else 0) := foldl_take_succ _ _ _ hk

omit [Host] G in
public theorem deg_le (es : List (Nat × Nat × E)) (c : Nat) : degrees es c ≤ es.length := by rw [degrees_eq]; exact List.countP_le_length

omit [Host] G in
/-- The code's bit of a condition. -/
theorem merge_bit {c : Prop} [Decidable c] : BinOp.merge.apply .W8 (BitVec.ofNat 64 0) (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 (if c then 1 else 0) := by split <;> rfl

/-- **Edge `k` is counted** (391 to 391 or 407). -/
theorem count_turn (hL : Left X gs es) (C : CountCut X k σ' p v e gv rv gs es st) : Eventually (step1 Host.exe) (fun st' ↦ CountCut X (k + 1) σ' p v e gv rv gs es st' ∨ Counted X σ' p v e gv rv gs es st') st := by
  obtain ⟨hpc, g, hb, hc, h224, hlt, hdx, hcx, h15, hbx, h12⟩ := C
  have hk := g.bld.kept G
  obtain ⟨-, hn0, hn, -⟩ := G.sizes
  have hel := hL.small.1
  obtain ⟨ha, hb2⟩ := hL.cols _ (List.getElem_mem hlt)
  have hle := hb.le
  have bm : (e.ptr, 40 * e.cap.toNat) ∈ e.block 40 := by rw [block_pos (by omega)]; exact List.mem_singleton_self _
  have hbo := edge_sub (X := X) (tmp := [(p, 8 * X.n)]) (v := v) (gv := gv) (rv := rv) _ bm
  have hpo : (p, 8 * X.n) ∈ [(p, 8 * X.n)] ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := .head _
  have W := fun i hi ↦ rec_words (i := i) (k := k) hb (j := k) hlt i rfl hi
  have hnd := own_nodup hk
  have np : ∀ b ∈ e.block 40 ++ (v.block 32 ++ (gv.block 32 ++ rv.flatMap (·.block 32)) ++ X.rest), b ∈ [(p, 8 * X.n)] ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 ∧ b ≠ (p, 8 * X.n) := fun b h ↦ by
    have h1 : b ∈ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := by
      simp only [grpBlocks, Ctx.rest, List.mem_append] at h ⊢
      tauto
    have h2 : (p, 8 * X.n) ∉ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := (List.nodup_cons.mp hnd).1
    exact ⟨List.mem_cons_of_mem _ h1, fun x ↦ h2 (x ▸ h1)⟩
  have hs := deg_succ hlt
  have hdk := deg_le (es.take k)
  have hkl : (es.take k).length ≤ k := by rw [List.length_take]; omega
  generalize es[k] = x at *
  obtain ⟨a, b, q⟩ := x
  simp only at ha hb2 hs
  have hap : Apart (off e.ptr (40 * k)) 40 (off p (8 * a)) 8 := apart_sub (own_apart hk hbo hpo (np _ (List.mem_append_left _ bm)).2) (own_live hk hbo).2.1 (own_live hk hpo).2.1 (by simp only; omega) (by simp only; omega) (by decide) (by decide)
  -- The first column.
  refine form_walk (A := degAT) (vs := [off e.ptr (40 * k), off p (8 * a), 0, BitVec.ofNat 64 a, BitVec.ofNat 64 b, BitVec.ofNat 64 (degrees (es.take k) a), 0, p, BitVec.ofNat 64 X.n, off e.ptr (40 * es.length), BitVec.ofNat 64 gs.length, BitVec.ofNat 64 es.length])
    (rs := [(off e.ptr (40 * k), 40), (off p (8 * a), 8)]) (bs := []) G hk g.bld.body.rbp wDegA rfl ⟨win_seen G hk hbo (by simp only; omega) (by decide), win_seen G hk hpo (by simp only; omega) (by decide), trivial⟩ ⟨⟨.inr hap, trivial⟩, trivial, trivial⟩ hpc rfl
    ⟨hdx.trans (by ev), hcx, hbx, h12, h15, trivial⟩ ⟨W 0 (by decide), W 1 (by decide), at_zero (hc.ws a ha), frame_in G.H rfl (.of hc.ptr rfl), trivial⟩ trivial
    ⟨by ev; rw [← BitVec.ofNat_mul]; exact off_congr (by omega), trivial⟩ (fun _ h ↦ by cases h) rfl rfl ⟨rfl, trivial, trivial⟩ g.bld.reach
    ⟨⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inr ⟨2, 0, 8, (p, 8 * X.n), 8 * a, 8, by decide +kernel, hpo, rfl, by simp only; omega, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩, trivial⟩
  · obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    rw [ofNat_word (by omega), ofNat_word (by omega)] at c1
    exact absurd ha c1
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, -⟩ := leaf_regs hl (l := [(.rdx, .ptr 1 0), (.rdi, .var 22), (.rax, .var 23), (.r8, .var 26), (.rcx, .var 28), (.rbx, .var 27), (.r12, .var 29), (.r15, .var 30)]) (by decide +kernel)
  obtain ⟨w1, -⟩ := leaf_words hl (r := 2) (l := [(0, .bin .add .W64 (.var 24) (.lit 1))]) (by decide +kernel) (b := off p (8 * a)) (n := 8) rfl
  ev at r1 r2 r3 r4 r5 r6 r7 r8 w1
  have s1 := s1 (e.block 40 ++ (v.block 32 ++ (gv.block 32 ++ rv.flatMap (·.block 32)) ++ X.rest)) (fun b h ↦ (np b h).1) fun h ↦ (np _ h).2 rfl
  have g1 := g.step G (tmp' := [(p, 8 * X.n)]) s1 k1 (fun _ h ↦ List.mem_append_right _ h) hr1
  have hW1 : Ws st1.data.dmem p (fun c ↦ BitVec.ofNat 64 (degrees (es.take k) c + if c = a then 1 else 0)) X.n :=
    hc.ws.put (N := 8 * X.n) (t := a) (K := 1) le_rfl (fun i hi hx ↦ q1 i hi (by omega)) (fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      simp only [Nat.add_zero, ite_true]
      rw [BitVec.ofNat_add]
      exact at_place w1 (by omega)) (fun w hw hx ↦ by simp only [show w ≠ a by omega, ite_false, Nat.add_zero]) fun w hw ↦ .inl hw
  have hpo1 := hpo
  -- The second.
  refine form_walk (A := degBT) (vs := [off p (8 * b), 0, off e.ptr (40 * k), BitVec.ofNat 64 a, BitVec.ofNat 64 b, BitVec.ofNat 64 (degrees (es.take k) b + if b = a then 1 else 0), 0, p, BitVec.ofNat 64 X.n, off e.ptr (40 * es.length), BitVec.ofNat 64 gs.length, BitVec.ofNat 64 es.length])
    (rs := [(off p (8 * b), 8)]) (bs := []) G k1 g1.bld.body.rbp wDegB rfl ⟨win_seen G k1 hpo (by simp only; omega) (by decide), trivial⟩ ⟨trivial, trivial⟩ hl.2.2 rfl
    ⟨r1, r2, r3, r4, r5, r6, r7, r8, trivial⟩ ⟨at_zero (hW1 b hb2), trivial⟩ trivial
    ⟨by ev; rw [← BitVec.ofNat_mul]; exact off_congr (by omega), trivial⟩ (fun _ h ↦ by cases h) rfl rfl ⟨rfl, trivial, trivial, trivial⟩ hr1
    ⟨⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st2 hl2 hr2 k2 s2 ↦ ?_⟩⟩, ⟨8, [(32, 40), (384, 392)], depth X.c.m0, by omega, .inr ⟨1, 0, 8, (p, 8 * X.n), 8 * b, 8, by decide +kernel, hpo, rfl, by simp only; omega, le_rfl, fun st2 hl2 hr2 k2 s2 q2 ↦ ?_⟩⟩,
      ⟨8, [(32, 40), (384, 392)], depth X.c.m0, by omega, .inr ⟨1, 0, 8, (p, 8 * X.n), 8 * b, 8, by decide +kernel, hpo, rfl, by simp only; omega, le_rfl, fun st2 hl2 hr2 k2 s2 q2 ↦ ?_⟩⟩, trivial⟩
  · obtain ⟨c1, -⟩ := hl2.2.1
    ev at c1
    rw [ofNat_word (by omega), ofNat_word (by omega)] at c1
    exact absurd hb2 c1
  all_goals
    obtain ⟨z1, z2, z3, z4, z5, -⟩ := leaf_regs hl2 (l := [(.rdx, .bin .add .W64 (.lit 40) (.var 21)), (.rcx, .var 28), (.rbx, .var 27), (.r12, .var 29), (.r15, .var 30)]) (by decide +kernel)
    obtain ⟨u1, -⟩ := leaf_words hl2 (r := 1) (l := [(0, .bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.var 22) (.var 23))) (.lit 1) (.lit 0))) (.var 24))]) (by decide +kernel) (b := off p (8 * b)) (n := 8) rfl
    obtain ⟨c1, -⟩ := hl2.2.1
    ev at z1 z2 z3 z4 z5 u1 c1
    rw [merge_bit, ← BitVec.ofNat_add] at u1
    have s2 := s2 (e.block 40 ++ (v.block 32 ++ (gv.block 32 ++ rv.flatMap (·.block 32)) ++ X.rest)) (fun b h ↦ (np b h).1) fun h ↦ (np _ h).2 rfl
    have g2 := g1.step G (tmp' := [(p, 8 * X.n)]) s2 k2 (fun _ h ↦ List.mem_append_right _ h) hr2
    have hW2 : Ws st2.data.dmem p (fun c ↦ BitVec.ofNat 64 (degrees (es.take (k + 1)) c)) X.n := by
      rw [hs]
      refine hW1.put (N := 8 * X.n) (t := b) (K := 1) le_rfl (fun i hi hx ↦ q2 i hi (by omega)) (fun j hj ↦ ?_) (fun w hw hx ↦ by simp only [show w ≠ b by omega, false_and, ite_false, Nat.add_zero]) fun w hw ↦ .inl hw
      obtain rfl : j = 0 := by omega
      have e1 : (if True ∧ a ≠ b then 1 else 0 : Nat) = if ¬BitVec.ofNat 64 a = BitVec.ofNat 64 b then 1 else 0 := by
        have e := num_eq (a := a) (b := b) (by omega) (by omega)
        by_cases h : a = b
        · simp [h]
        · simp [h, e]
      simp only [Nat.add_zero]
      rw [e1, Nat.add_comm]
      exact at_place u1 (by omega)
    have hb' : Buf st2.data.dmem e 5 edgeR es := (hb.same fun b h ↦ s1.blocks.same (List.mem_append_left _ h) le_rfl).same fun b h ↦ s2.blocks.same (List.mem_append_left _ h) le_rfl
    have f := fun {o u : Nat} (h1 : clearAll [] [o] = true) (h2 : clearAll [(32, 40), (384, 392)] [o] = true) (h : FW X.c st.data o u) ↦ s2.word h2 (.head _) (s1.word h1 (.head _) h)
    have f1 := f (o := 192) rfl (by decide +kernel) hc.ptr
    have f2 := f (o := 224) rfl (by decide +kernel) h224
    have e40 : 40#64 + off e.ptr (40 * k) = off e.ptr (40 * (k + 1)) := (BitVec.add_comm _ _).trans (by word)
    rw [e40] at z1
    rw [e40, off_eq (by omega) (by omega)] at c1
  · exact .done _ (.inl ⟨hl2.2.2, g2, hb', ⟨f1, hW2⟩, f2, by omega, z1, z2, z5, z3, z4⟩)
  · rw [List.take_of_length_le (show es.length ≤ k + 1 by omega)] at hW2
    exact .done _ (.inr ⟨hl2.2.2, g2, hL, fun h ↦ by rw [h] at hlt; exact absurd hlt (Nat.not_lt_zero _), hb', ⟨f1, hW2⟩, f2, z5, z3, z4⟩)

/-- **The counts of a turn** (378 to 407). -/
public theorem count_part (F : Callees X Sm Sr) (C : TurnCut X σ' v e gv rv gs es st) : Goes X (fun st' ↦ ∃ σ' p, Counted X σ' p v e gv rv gs es st') st := by
  obtain ⟨hpc, g, hL, hs, hb, h15, hbx, h12⟩ := C
  have hk := g.bld.kept G
  obtain ⟨-, hn0, hn, -⟩ := G.sizes
  have hel := hL.small.1
  have h0 := List.length_pos_iff.mpr hs
  have hsy : "calloc" ∈ runtimeSyms := by decide +kernel
  refine form_walk (A := grpT) (vs := [gotAddr "calloc", 0, BitVec.ofNat 64 es.length, BitVec.ofNat 64 X.n, BitVec.ofNat 64 gs.length]) (rs := [(gotAddr "calloc", 8)]) (bs := []) G hk g.bld.body.rbp wGrp rfl ⟨got_seen G.H hk hsy, trivial⟩ ⟨trivial, trivial⟩ hpc rfl
    ⟨h15, hbx, h12, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) rfl rfl ⟨rfl, trivial⟩ g.bld.reach ⟨⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · show ByteWord st.data.dmem (gotAddr "calloc" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "calloc").toBitVec
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact got_label hk hsy
  obtain ⟨r1, r2, r3, d1, d2, -⟩ := leaf_regs hl (l := [(.r15, .var 21), (.rbx, .var 22), (.r12, .var 23), (.rdi, .bin .mul .W64 (.var 22) (.lit 8)), (.rsi, .lit 1)]) (by decide +kernel)
  ev at r1 r2 r3 d1 d2
  rw [← BitVec.ofNat_mul] at d1
  refine calloc_step G.H F.calloc F.libc k1 hl.2.2.1 (n := 8 * X.n) (by rw [d1, d2, ofNat_word (by omega)]; show X.n * 8 * 1 = _; omega) (by omega) hr1 (fun st2 σ2 hax why k2 a2 ↦ ?_) fun st2 σ2 hax hal hz k2 a2 ↦ ?_
  all_goals
    have s2 := s1.trans (Stay.after a2) fun _ h ↦ h
    have z1 := (a2.regs .r15 rfl).trans r1
    have z2 := (a2.regs .rbx rfl).trans r2
    have z3 := (a2.regs .r12 rfl).trans r3
    have hE : FW X.c st2.data 1544 e.ptr.toNat := s2.word (os := [1544]) rfl (.head _) g.hdr.2
  · refine form_walk (A := cntT) (vs := [0, reg st2.data .rax, BitVec.ofNat 64 es.length, BitVec.ofNat 64 X.n, BitVec.ofNat 64 gs.length, e.ptr]) (rs := []) (bs := []) G k2 (s2.rbp.trans g.bld.body.rbp) wCnt rfl trivial trivial (a2.pc.trans hl.2.2.2) rfl
      ⟨z1, z2, z3, rfl, trivial⟩ ⟨frame_in G.H rfl (.of hE rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨rfl, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨0, [(192, 200)], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, ⟨8, [(192, 200), (224, 232)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, trivial⟩
    · obtain ⟨q1, -⟩ := leaf_regs hl3 (l := [(.rdi, .lit 8)]) (by decide +kernel)
      have hx : RefusedExit st3 := refused_raw hl3.2.2.1 (by rw [show reg st3.data .rdi = 8#64 from q1]; decide) why
      exact .done _ (.inr (refused_of (form_sites (382, "calloc@GOTPCREL") (by decide)) rfl hx (hl.2.2.2 ▸ a2.answered (· = 0) hax st3 hr3)))
    · obtain ⟨c1, -⟩ := hl3.2.1
      ev at c1
      exact absurd hax c1
  · refine form_walk (A := cntT) (vs := [0, reg st2.data .rax, BitVec.ofNat 64 es.length, BitVec.ofNat 64 X.n, BitVec.ofNat 64 gs.length, e.ptr]) (rs := []) (bs := []) G k2 (s2.rbp.trans g.bld.body.rbp) wCnt rfl trivial trivial (a2.pc.trans hl.2.2.2) rfl
      ⟨z1, z2, z3, rfl, trivial⟩ ⟨frame_in G.H rfl (.of hE rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨rfl, trivial, trivial⟩ a2.reach
      ⟨⟨0, [(192, 200)], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, ⟨8, [(192, 200), (224, 232)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, trivial⟩
    · obtain ⟨c1, -⟩ := hl3.2.1
      ev at c1
      exact absurd c1 hax
    · obtain ⟨q1, q2, q3, q4, q5, -⟩ := leaf_regs hl3 (l := [(.rdx, .var 24), (.rcx, .bin .add .W64 (.var 24) (.bin .mul .W64 (.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 21) (.lit 4))) (.lit 8))), (.r15, .var 21), (.rbx, .var 22), (.r12, .var 23)]) (by decide +kernel)
      obtain ⟨w1, w2, -⟩ := leaf_fws G.H rfl hl3 (l := [(192, .var 20), (224, .var 24)]) (by decide +kernel)
      ev at q1 q2 q3 q4 q5 w1 w2
      have s3' : Stay X.c _ ([] ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) st.data st3.data := s2.trans (s3.sub fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h
      have hW : Ws st3.data.dmem (reg st2.data .rax) (fun c ↦ BitVec.ofNat 64 (degrees (es.take 0) c)) X.n := fun w hw ↦ by
        have h1 : ProverAsm.Runtime.WordAt st2.data.dmem (off (reg st2.data .rax) (8 * w)) 8 (BitVec.ofNat 64 0).toNat := ByteWord.word fun i hi ↦ by
          have hl : 8 * w + i < (List.replicate (8 * X.n) (0 : UInt8)).length := by rw [List.length_replicate]; omega
          have := hz (8 * w + i) hl
          rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, this, List.getElem_replicate]
          interval_cases i <;> rfl
        exact word_same h1 ((s3.blocks.same (.head _) le_rfl).part _ _ (by simp only; omega))
      refine (loop_down (Inv := fun n st ↦ ∃ k, n = es.length - k ∧ CountCut X k σ2 (reg st2.data .rax) v e gv rv gs es st) (fun n st ⟨k, hn, C⟩ ↦ (count_turn G hL C).mono fun _ hx ↦ hx.imp (fun C2 ↦ ⟨es.length - (k + 1), by have := C.lt; omega, k + 1, rfl, C2⟩) id)
        (es.length - 0) st3 ⟨0, rfl, hl3.2.2, g.step G s3' k3 grp_sub hr3, hb.same fun b h ↦ s3'.blocks.same (edge_sub b h) le_rfl, ⟨w1, hW⟩, w2, h0, q1.trans off_zero.symm, q2.trans ?_, q3, q4, q5⟩).mono fun _ hx ↦ .inl ⟨_, _, hx⟩
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
      exact off_congr (by omega)

#guard_axioms count_part

end

end

end ProverAsm.Bus.X64.Table.Prove.Form
