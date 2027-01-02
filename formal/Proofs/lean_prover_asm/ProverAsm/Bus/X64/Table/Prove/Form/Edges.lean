module

public import ProverAsm.Bus.X64.Table.Prove.Form.Lin
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Bus.X64.Table.Prove.Form.EdgeWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.EdgeWalks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The edges of a form (185 to 261)

`edges_part`: from `LinDone` to `EdgesIn`: each pair of columns that a product names is once in the `Vec` `e`, with the sum of its coefficients; or there is no product; or an allocation was refused.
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

/-- **The linear part while the rest is built**: its buffer `v`, and the words that have it. -/
structure LinHeld [Kraken.Labels] (X : Ctx) (v : VecHdr) (m : MachineData) : Prop where
  cap : FW X.c m 1408 v.cap.toNat
  ptr : FW X.c m 544 v.ptr.toNat
  len : FW X.c m 96 (linOf X.t.coeffs).length
  buf : Buf m.dmem v 4 linR (linOf X.t.coeffs)

/-- **The `Vec` of the edges** `es` at 1536, its buffer `e`. -/
structure EdgesAt [Kraken.Labels] (X : Ctx) (e : VecHdr) (es : List (Nat × Nat × E)) (m : MachineData) : Prop where
  hdr : HdrAt X m 1536 e
  len : FW X.c m 1552 es.length
  buf : Buf m.dmem e 5 edgeR es

/-- The edges of the first `t` products. -/
abbrev Ctx.es (X : Ctx) (t : Nat) : List (Nat × Nat × E) := edgeFold (X.t.prods.take t)

/-- **Inside the loop over the products**, at product `t`. -/
structure InProds [Host] (X : Ctx) (t : Nat) (σ' : RtState) (v e : VecHdr) (st : MachineState) : Prop where
  bld : Bld X σ' (v.block 32 ++ e.block 40) st
  lin : LinHeld X v st.data
  edges : EdgesAt X e (X.es t) st.data
  lt : t < X.t.prods.length
  rbx : reg st.data .rbx = off X.b.prods (40 * t)
  stop : FW X.c st.data 480 (off X.b.prods (40 * X.t.prods.length)).toNat

/-- **Before product `t`** (217). -/
structure ProdCut [Host] (X : Ctx) (t : Nat) (σ' : RtState) (v e : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 217)
  rax : reg st.data .rax = e.ptr
  inp : InProds X t σ' v e st

/-- **All products are in** (261). -/
structure EdgesIn [Host] (X : Ctx) (σ' : RtState) (v e : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 261)
  bld : Bld X σ' (v.block 32 ++ e.block 40) st
  lin : LinHeld X v st.data
  edges : EdgesAt X e (edgeFold X.t.prods) st.data

/-- **No edge is left** (277). -/
structure NoEdges [Host] (X : Ctx) (σ' : RtState) (v e : VecHdr) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 277)
  bld : Bld X σ' (v.block 32 ++ e.block 40) st
  lin : LinHeld X v st.data
  hdr : HdrAt X st.data 1536 e
  small : 40 * e.cap.toNat < 2 ^ 63
  groups : HdrAt X st.data 1152 ⟨0, 8⟩ ∧ FW X.c st.data 1168 0
  none : edgesOf X.t.prods = []
  r14 : reg st.data .r14 = BitVec.ofNat 64 (linOf X.t.coeffs).length

end

/-- The edge of a product: its columns in order. -/
def edgeOf (p : Nat × Nat × E) : Nat × Nat × E := (min p.1 p.2.1, max p.1 p.2.1, p.2.2)

/-- The registers and words that have the edge `p`. -/
structure HasEdge [Kraken.Labels] (X : Ctx) (p : Nat × Nat × E) (m : MachineData) : Prop where
  lt : p.1 < 2 ^ 64 ∧ p.2.1 < 2 ^ 64
  r12 : reg m .r12 = BitVec.ofNat 64 p.1
  r14 : reg m .r14 = BitVec.ofNat 64 p.2.1
  r15 : reg m .r15 = limb p.2.2 2
  low : FW X.c m 192 (limb p.2.2 0).toNat ∧ FW X.c m 200 (limb p.2.2 1).toNat

/-- **The search at edge `j`** (239), none before it has the pair. -/
structure Seek [Host] (X : Ctx) (t j : Nat) (σ' : RtState) (v e : VecHdr) (p : Nat × Nat × E) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 239)
  rax : reg st.data .rax = e.ptr
  inp : InProds X t σ' v e st
  edge : HasEdge X p st.data
  lt : j < (X.es t).length
  miss : ∀ i (hi : i < (X.es t).length), i < j → ¬((X.es t)[i].1 = p.1 ∧ (X.es t)[i].2.1 = p.2.1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (X.es t).length
  rcx : reg st.data .rcx = BitVec.ofNat 64 (40 * j)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (40 * (X.es t).length)

/-- **The pair is new** (253). -/
structure Fresh [Host] (X : Ctx) (t : Nat) (σ' : RtState) (v e : VecHdr) (p : Nat × Nat × E) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 253)
  rax : reg st.data .rax = e.ptr
  inp : InProds X t σ' v e st
  edge : HasEdge X p st.data
  miss : ∀ i (hi : i < (X.es t).length), ¬((X.es t)[i].1 = p.1 ∧ (X.es t)[i].2.1 = p.2.1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (X.es t).length

/-- **The new edge has a place** (204). -/
structure Place [Host] (X : Ctx) (t : Nat) (σ' : RtState) (v e : VecHdr) (p : Nat × Nat × E) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 204)
  rax : reg st.data .rax = e.ptr
  inp : InProds X t σ' v e st
  edge : HasEdge X p st.data
  miss : ∀ i (hi : i < (X.es t).length), ¬((X.es t)[i].1 = p.1 ∧ (X.es t)[i].2.1 = p.2.1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (X.es t).length
  room : (X.es t).length < e.cap.toNat

section
variable [Host] {X : Ctx} {σ' σ'' : RtState} {st st' : MachineState} {v e : VecHdr} {t j Sm Sr : Nat} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

public theorem LinHeld.stay (h : LinHeld X v m) (s : Stay X.c L bs m m') (hb : ∀ b ∈ v.block 32, b ∈ bs) (hc : clearAll L [1408, 544, 96] = true := by decide +kernel) : LinHeld X v m' :=
  ⟨s.word hc (by decide) h.cap, s.word hc (by decide) h.ptr, s.word hc (by decide) h.len, h.buf.same fun b hx ↦ s.blocks.same (hb b hx) le_rfl⟩

public theorem EdgesAt.stay {es : List (Nat × Nat × E)} (h : EdgesAt X e es m) (s : Stay X.c L bs m m') (hb : ∀ b ∈ e.block 40, b ∈ bs) (hc : clearAll L [1536, 1544, 1552] = true := by decide +kernel) : EdgesAt X e es m' :=
  ⟨⟨s.word hc (by decide) h.hdr.1, s.word hc (by decide) h.hdr.2⟩, s.word hc (by decide) h.len, h.buf.same fun b hx ↦ s.blocks.same (hb b hx) le_rfl⟩

theorem addEdge_facts {n : Nat} {p : Nat × Nat × E} (hp : p.1 < n ∧ p.2.1 < n) : ∀ {es : List (Nat × Nat × E)}, (∀ x ∈ es, x.1 < n ∧ x.2.1 < n) → (∀ x ∈ addEdge es p, x.1 < n ∧ x.2.1 < n) ∧ (addEdge es p).length ≤ es.length + 1
  | [], _ => ⟨fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hp, le_rfl⟩
  | y :: es, h => by
    obtain ⟨a, b, q⟩ := p
    have hy := h y (.head _)
    have ih := addEdge_facts hp (es := es) fun x hx ↦ h x (.tail _ hx)
    unfold addEdge
    split
    · exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ hy) fun hx ↦ h x (.tail _ hx), by simp⟩
    · exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ hy) (ih.1 x), by simpa using ih.2⟩

/-- The edges are over the columns, and no more than the products. -/
theorem edgeFold_facts {n : Nat} (ps : List (Nat × Nat × E)) (hp : ∀ x ∈ ps, x.1 < n ∧ x.2.1 < n) : (∀ x ∈ edgeFold ps, x.1 < n ∧ x.2.1 < n) ∧ (edgeFold ps).length ≤ ps.length := by
  unfold edgeFold
  have key : ∀ (ps es : List (Nat × Nat × E)), (∀ x ∈ ps, x.1 < n ∧ x.2.1 < n) → (∀ x ∈ es, x.1 < n ∧ x.2.1 < n) → (∀ x ∈ ps.foldl (fun es (a, b, q) ↦ addEdge es (min a b, max a b, q)) es, x.1 < n ∧ x.2.1 < n) ∧
      (ps.foldl (fun es (a, b, q) ↦ addEdge es (min a b, max a b, q)) es).length ≤ es.length + ps.length := by
    intro ps
    induction ps with
    | nil => exact fun es _ h ↦ ⟨h, le_rfl⟩
    | cons p ps ih =>
      intro es h1 h2
      obtain ⟨a, b, q⟩ := p
      have hp := h1 _ (.head _)
      obtain ⟨f1, f2⟩ := addEdge_facts (n := n) (p := (min a b, max a b, q)) ⟨by simp only at hp ⊢; omega, by simp only at hp ⊢; omega⟩ h2
      obtain ⟨g1, g2⟩ := ih _ (fun x hx ↦ h1 x (.tail _ hx)) f1
      exact ⟨g1, by rw [List.length_cons]; exact g2.trans (by omega)⟩
  have := key ps [] hp (fun _ h ↦ absurd h List.not_mem_nil)
  simpa using this

public theorem es_facts (G : Good X) (t : Nat) : (∀ x ∈ X.es t, x.1 < X.n ∧ x.2.1 < X.n) ∧ (X.es t).length ≤ X.t.prods.length := by
  obtain ⟨h1, h2⟩ := edgeFold_facts (X.t.prods.take t) fun x hx ↦ G.sizes.2.2.2.1 x (List.mem_of_mem_take hx)
  exact ⟨h1, h2.trans (by rw [List.length_take]; omega)⟩

theorem es_succ (ht : t < X.t.prods.length) : X.es (t + 1) = addEdge (X.es t) (edgeOf X.t.prods[t]) := foldl_take_succ _ _ _ ht

/-- What a product comes to. -/
def ProdNext (X : Ctx) (t : Nat) (st : MachineState) : Prop := (∃ σ' v e, ProdCut X t σ' v e st) ∨ ∃ σ' v e, EdgesIn X σ' v e st

/-- **The next product, or the end.** -/
theorem prod_next (G : Good X) (ht : t < X.t.prods.length) (B : Bld X σ' (v.block 32 ++ e.block 40) st) (hL : LinHeld X v st.data) (hE : EdgesAt X e (X.es (t + 1)) st.data)
    (h : (st.pc = Host.addrOf (X.k + 217) ∧ off X.b.prods (40 * t) + 40#64 ≠ off X.b.prods (40 * X.t.prods.length) ∧ reg st.data .rax = e.ptr ∧ reg st.data .rbx = off X.b.prods (40 * t) + 40#64 ∧
      FW X.c st.data 480 (off X.b.prods (40 * X.t.prods.length)).toNat) ∨ (st.pc = Host.addrOf (X.k + 261) ∧ off X.b.prods (40 * t) + 40#64 = off X.b.prods (40 * X.t.prods.length))) : ProdNext X (t + 1) st := by
  have hn := G.sizes.2.2.2.2
  have e40 : off X.b.prods (40 * t) + 40#64 = off X.b.prods (40 * (t + 1)) := by word
  rw [e40] at h
  rcases h with ⟨hpc, hne, hax, hbx, hs⟩ | ⟨hpc, he⟩
  · exact .inl ⟨σ', v, e, hpc, hax, B, hL, hE, Nat.lt_of_le_of_ne ht fun x ↦ hne (by rw [x]), hbx, hs⟩
  · have x : t + 1 = X.t.prods.length := by have := (off_eq (by omega) (by omega)).mp he; omega
    have x2 : X.es (t + 1) = edgeFold X.t.prods := congrArg edgeFold (List.take_of_length_le (by rw [x]))
    exact .inr ⟨σ', v, e, hpc, B, hL, x2 ▸ hE⟩

theorem min_word {x y : BitVec 64} {a b : Nat} (hx : x = BitVec.ofNat 64 a) (hy : y = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if y.toNat < x.toNat then y else x) = BitVec.ofNat 64 (min a b) ∧ (if ¬y.toNat < x.toNat ∧ ¬y = x then y else x) = BitVec.ofNat 64 (max a b) := by
  subst hx hy
  simp only [ofNat_word ha, ofNat_word hb, num_eq hb ha]
  constructor <;> split <;> congr 1 <;> omega

section
variable (G : Good X)
include G

/-- The words of the edges' block. -/
theorem edge_block (hE : EdgesAt X e (X.es t) st.data) (hj : j < (X.es t).length) : (e.ptr, 40 * e.cap.toNat) ∈ e.block 40 ∧ 40 * j + 40 ≤ 40 * e.cap.toNat ∧ 40 * e.cap.toNat < 2 ^ 63 := by
  have := hE.buf.le
  have := hE.buf.size
  exact ⟨by rw [block_pos (by omega)]; exact List.mem_singleton_self _, by omega, by omega⟩

theorem InProds.kept (I : InProds X t σ' v e st) : KeptC X.c (depth X.c.m0) σ' X.lines (v.block 32 ++ e.block 40 ++ X.rest) st.data := by
  have := I.bld.kept G
  rwa [List.append_assoc _ X.P.tabs] at this

/-- **The loop's state across a step that writes the frame alone.** -/
theorem InProds.quiet (I : InProds X t σ' v e st) (s : Stay X.c L (v.block 32 ++ e.block 40 ++ X.rest) st.data st'.data) (hk : KeptC X.c (depth X.c.m0) σ' X.lines (v.block 32 ++ e.block 40 ++ X.rest) st'.data) (hr : Reaches X.s0 st')
    (hbx : reg st'.data .rbx = off X.b.prods (40 * t)) (h1 : clearAll L baseOs = true := by decide +kernel) (h2 : clearAll L [1408, 544, 96] = true := by decide +kernel) (h3 : clearAll L [1536, 1544, 1552] = true := by decide +kernel)
    (h4 : clearAll L [480] = true := by decide +kernel) : InProds X t σ' v e st' :=
  ⟨I.bld.step G s (by rwa [List.append_assoc _ X.P.tabs]) (fun _ h ↦ List.mem_append_right _ h) hr h1, I.lin.stay s (fun _ h ↦ List.mem_append_left _ (List.mem_append_left _ h)) h2,
    I.edges.stay s (fun _ h ↦ List.mem_append_left _ (List.mem_append_right _ h)) h3, I.lt, hbx, s.word h4 (.head _) I.stop⟩

/-- **A product** (217): its edge is made. -/
theorem prod_read (C : ProdCut X t σ' v e st) : Eventually (step1 Host.exe) (fun st' ↦ Fresh X t σ' v e (edgeOf (X.t.prods.getD t default)) st' ∨ Seek X t 0 σ' v e (edgeOf (X.t.prods.getD t default)) st') st := by
  obtain ⟨hpc, hax, I⟩ := C
  have ht := I.lt
  have hk := I.kept G
  obtain ⟨-, -, hn, hp, hpl⟩ := G.sizes
  have hpt := hp _ (List.getElem_mem ht)
  have el := (es_facts G t).2
  obtain ⟨sp, wp⟩ := G.prod hk ht
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  generalize X.t.prods[t] = p at *
  have key : ∀ (lf : Leaf) (st1 : MachineState), (QuietAt lf.S 8 [(192, 208)] && regsAt lf.S [(.rax, .var 25), (.rbx, .ptr 1 0), (.r12, .ite (.cmp .ult .W64 (.var 21) (.var 20)) (.var 21) (.var 20)),
      (.r14, .ite (.and (.not (.cmp .ult .W64 (.var 21) (.var 20))) (.not (.cmp .eq .W64 (.var 21) (.var 20)))) (.var 21) (.var 20)), (.r15, .var 24), (.r13, .var 26)] && fwsAt prodT lf.S [(192, .var 22), (200, .var 23)]) = true →
      lf.Holds (prodT.envAt X.k (gh X.c [off X.b.prods (40 * t), edgeR p 0, edgeR p 1, edgeR p 2, edgeR p 3, edgeR p 4, e.ptr, BitVec.ofNat 64 (X.es t).length]) st.data) X.k st1 → Reaches X.s0 st1 →
      KeptC X.c (depth X.c.m0) σ' X.lines (v.block 32 ++ e.block 40 ++ X.rest) st1.data → Stay X.c [(192, 208)] (v.block 32 ++ e.block 40 ++ X.rest) st.data st1.data →
      reg st1.data .rax = e.ptr ∧ InProds X t σ' v e st1 ∧ HasEdge X (edgeOf p) st1.data ∧ reg st1.data .r13 = BitVec.ofNat 64 (X.es t).length := fun lf st1 ok hl hr1 k1 s1 ↦ by
    simp only [Bool.and_eq_true] at ok
    obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := leaf_regs hl ok.1.2
    obtain ⟨w1, w2, -⟩ := leaf_fws G.H rfl hl ok.2
    ev at r1 r2 r3 r4 r5 r6 w1 w2
    obtain ⟨m1, m2⟩ := min_word (x := edgeR p 0) (y := edgeR p 1) (a := p.1) (b := p.2.1) rfl rfl (by omega) (by omega)
    exact ⟨r1, I.quiet G s1 k1 hr1 r2, ⟨⟨by show min _ _ < _; omega, by show max _ _ < _; omega⟩, r3.trans m1, r4.trans m2, r5, w1, w2⟩, r6⟩
  refine form_walk (A := prodT) (vs := [off X.b.prods (40 * t), edgeR p 0, edgeR p 1, edgeR p 2, edgeR p 3, edgeR p 4, e.ptr, BitVec.ofNat 64 (X.es t).length]) (rs := [(off X.b.prods (40 * t), 40)]) (bs := [(192, 16)]) G hk I.bld.body.rbp wProd rfl
    ⟨sp, trivial⟩ ⟨trivial, trivial⟩ hpc rfl ⟨I.rbx.trans (add_ofInt_zero _).symm, hax, trivial⟩
    ⟨.of (wp 0 (by decide)) rfl, .of (wp 1 (by decide)) rfl, .of (wp 2 (by decide)) rfl, .of (wp 3 (by decide)) rfl, .of (wp 4 (by decide)) rfl, frame_in G.H rfl (.ofNat I.edges.len), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl (by decide)
    ⟨trivial, trivial, trivial⟩ I.bld.reach
    ⟨⟨8, [(192, 208)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [(192, 208)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · obtain ⟨a1, a2, a3, a4⟩ := key _ _ (by decide +kernel) hl hr1 k1 s1
    obtain ⟨c1, -⟩ := hl.2.1
    ev at c1
    have h0 := (num_eq (by omega) (by decide)).mp c1
    exact .done _ (.inl ⟨hl.2.2, a1, a2, a3, fun i hi ↦ by omega, a4⟩)
  · obtain ⟨a1, a2, a3, a4⟩ := key _ _ (by decide +kernel) hl hr1 k1 s1
    obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, -⟩ := leaf_regs hl (l := [(.rcx, .lit 0), (.rdx, .bin .add .W64 (.bin .mul .W64 (.var 26) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 26) (.lit 8)) (.lit 4)))]) (by decide +kernel)
    ev at c1 r1 r2
    have h0 : ¬(X.es t).length = 0 := fun h ↦ c1 (by rw [h])
    exact .done _ (.inr ⟨hl.2.2, a1, a2, a3, by omega, fun _ _ h ↦ absurd h (Nat.not_lt_zero _), a4, r1, r2.trans (by word)⟩)

omit G in
theorem HasEdge.stay {p : Nat × Nat × E} (h : HasEdge X p m) (s : Stay X.c L bs m m') (h12 : reg m' .r12 = BitVec.ofNat 64 p.1) (h14 : reg m' .r14 = BitVec.ofNat 64 p.2.1) (h15 : reg m' .r15 = limb p.2.2 2)
    (hc : clearAll L [192, 200] = true := by decide +kernel) : HasEdge X p m' := ⟨h.lt, h12, h14, h15, s.word hc (by decide) h.low.1, s.word hc (by decide) h.low.2⟩

omit [Host] G in
theorem limb_add (a b : E) : ∀ i < 3, limb (a + b) i = limb a i ^^^ limb b i := fun i hi ↦ by
  obtain ⟨h0, h1, h2⟩ := limbs_add a b
  interval_cases i
  exacts [h0, h1, h2]

/-- **One more search step** (239). -/
theorem seek_turn {p : Nat × Nat × E} (hp : X.es (t + 1) = addEdge (X.es t) p) (C : Seek X t j σ' v e p st) : Goes X (fun st' ↦ Seek X t (j + 1) σ' v e p st' ∨ Fresh X t σ' v e p st' ∨ ProdNext X (t + 1) st') st := by
  obtain ⟨hpc, hax, I, he, hj, hmiss, h13, hcx, hdx⟩ := C
  have hk := I.kept G
  obtain ⟨-, -, hn, -, hpl⟩ := G.sizes
  obtain ⟨hes, hel⟩ := es_facts G t
  obtain ⟨bm, hb1, hb2⟩ := edge_block G I.edges hj
  have hbo : (e.ptr, 40 * e.cap.toNat) ∈ v.block 32 ++ e.block 40 ++ X.rest := List.mem_append_left _ (List.mem_append_right _ bm)
  have hx := hes _ (List.getElem_mem hj)
  have hW : ∀ i < 5, ByteWord st.data.dmem (off e.ptr (40 * j) + BitVec.ofNat 64 (8 * i)) 8 (edgeR (X.es t)[j] i) := fun i hi ↦ by rw [off_add]; exact .of (I.edges.buf.ws.get (i := j) (j := i) hj hi) rfl
  have ht := I.lt
  have hpb := he.lt
  generalize hW0 : ([off e.ptr (40 * j), edgeR (X.es t)[j] 0, edgeR (X.es t)[j] 1, edgeR (X.es t)[j] 2, edgeR (X.es t)[j] 3, edgeR (X.es t)[j] 4, e.ptr, BitVec.ofNat 64 (X.es t).length, BitVec.ofNat 64 (40 * j),
      BitVec.ofNat 64 (40 * (X.es t).length), BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2.1, limb p.2.2 0, limb p.2.2 1, limb p.2.2 2, off X.b.prods (40 * t), off X.b.prods (40 * X.t.prods.length)] : List (BitVec 64)) = vs
  -- The edge has another pair.
  have skip : ∀ (lf : Leaf) (st1 : MachineState), regsAt lf.S [(.rax, .var 25), (.rbx, .var 34), (.r12, .var 29), (.r14, .var 30), (.r15, .var 33), (.r13, .var 26), (.rcx, .bin .add .W64 (.lit 40) (.var 27)), (.rdx, .var 28)] = true →
      lf.Holds (findT.envAt X.k (gh X.c vs) st.data) X.k st1 → Reaches X.s0 st1 → KeptC X.c (depth X.c.m0) σ' X.lines (v.block 32 ++ e.block 40 ++ X.rest) st1.data → Stay X.c [] (v.block 32 ++ e.block 40 ++ X.rest) st.data st1.data →
      ¬((X.es t)[j].1 = p.1 ∧ (X.es t)[j].2.1 = p.2.1) →
      ((st1.pc = Host.addrOf (X.k + 253) ∧ BitVec.ofNat 64 (40 * (X.es t).length) = BitVec.ofNat 64 40 + BitVec.ofNat 64 (40 * j)) ∨ (st1.pc = Host.addrOf (X.k + 239) ∧ ¬BitVec.ofNat 64 (40 * (X.es t).length) = BitVec.ofNat 64 40 + BitVec.ofNat 64 (40 * j))) →
      Seek X t (j + 1) σ' v e p st1 ∨ Fresh X t σ' v e p st1 := fun lf st1 ok hl hr1 k1 s1 hm h ↦ by
    subst hW0
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, -⟩ := leaf_regs hl ok
    ev at r1 r2 r3 r4 r5 r6 r7 r8
    have I' := I.quiet G s1 k1 hr1 r2
    have he' := he.stay s1 r3 r4 r5
    have miss' : ∀ i (hi : i < (X.es t).length), i < j + 1 → ¬((X.es t)[i].1 = p.1 ∧ (X.es t)[i].2.1 = p.2.1) := fun i hi h ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact hmiss i hi h
      · exact hm
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at h
    rcases h with ⟨hpc1, h⟩ | ⟨hpc1, h⟩
    · exact .inr ⟨hpc1, r1, I', he', fun i hi ↦ miss' i hi (by omega), r6⟩
    · exact .inl ⟨hpc1, r1, I', he', by omega, miss', r6, r7.trans (by word), r8⟩
  -- The edge has the pair.
  have hit : ∀ (lf : Leaf) (st1 : MachineState), (regsAt lf.S [(.rax, .var 25), (.rbx, .bin .add .W64 (.lit 40) (.var 34))] && wordsAt findT lf.S 1 [(0, .var 20), (8, .var 21), (16, .bin .xor .W64 (.var 31) (.var 22)), (24, .bin .xor .W64 (.var 32) (.var 23)),
      (32, .bin .xor .W64 (.var 24) (.var 33))]) = true →
      lf.Holds (findT.envAt X.k (gh X.c vs) st.data) X.k st1 → Reaches X.s0 st1 → KeptC X.c (depth X.c.m0) σ' X.lines (v.block 32 ++ e.block 40 ++ X.rest) st1.data →
      Stay X.c [] (v.block 32 ++ X.rest) st.data st1.data → (∀ i < 40 * e.cap.toNat, (i < 40 * j + 0 ∨ 40 * j + 40 ≤ i) → st1.data.dmem.get? (off e.ptr i) = st.data.dmem.get? (off e.ptr i)) →
      ((X.es t)[j].1 = p.1 ∧ (X.es t)[j].2.1 = p.2.1) →
      ((st1.pc = Host.addrOf (X.k + 217) ∧ off X.b.prods (40 * t) + 40#64 ≠ off X.b.prods (40 * X.t.prods.length)) ∨ (st1.pc = Host.addrOf (X.k + 261) ∧ off X.b.prods (40 * t) + 40#64 = off X.b.prods (40 * X.t.prods.length))) →
      ProdNext X (t + 1) st1 := fun lf st1 ok hl hr1 k1 s1 q1 hm h ↦ by
    subst hW0
    simp only [Bool.and_eq_true] at ok
    obtain ⟨r1, r2, -⟩ := leaf_regs hl ok.1
    obtain ⟨w0, w1, w2, w3, w4, -⟩ := leaf_words hl ok.2 (b := off e.ptr (40 * j)) (n := 40) rfl
    ev at r1 r2 w0 w1 w2 w3 w4
    have r2 := r2.trans (BitVec.add_comm _ _)
    have hE : EdgesAt X e (X.es (t + 1)) st1.data := by
      rw [hp, show p = (p.1, p.2.1, p.2.2) from rfl, addEdge_found hj (fun i hi ↦ hmiss i (by omega) hi) hm]
      obtain ⟨a1, a2, a3, a4⟩ := limb_add (X.es t)[j].2.2 p.2.2 |> fun h ↦ And.intro (h 0 (by decide)) (And.intro (h 1 (by decide)) (And.intro (h 2 (by decide)) trivial))
      refine ⟨⟨s1.word (os := [1536]) rfl (.head _) I.edges.hdr.1, s1.word (os := [1544]) rfl (.head _) I.edges.hdr.2⟩, by rw [List.length_set]; exact s1.word (os := [1552]) rfl (.head _) I.edges.len,
        ⟨by rw [List.length_set]; exact I.edges.buf.le, I.edges.buf.size, I.edges.buf.ne, I.edges.buf.al, I.edges.buf.ws.set hj (Nat.mul_le_mul_left _ I.edges.buf.le) (fun i hi hx ↦ q1 i hi (by omega)) fun i hi ↦ ?_⟩⟩
      interval_cases i
      · exact at_place (by rw [← hm.1]; exact w0) (by omega)
      · exact at_place (by rw [← hm.2]; exact w1) (by omega)
      · exact at_place (by show ProverAsm.Runtime.WordAt _ _ 8 (limb _ 0).toNat; rw [a1, BitVec.xor_comm]; exact w2) (by omega)
      · exact at_place (by show ProverAsm.Runtime.WordAt _ _ 8 (limb _ 1).toNat; rw [a2, BitVec.xor_comm]; exact w3) (by omega)
      · exact at_place (by show ProverAsm.Runtime.WordAt _ _ 8 (limb _ 2).toNat; rw [a3]; exact w4) (by omega)
    refine prod_next G ht (I.bld.step G s1 (by rwa [List.append_assoc _ X.P.tabs]) (fun _ h ↦ List.mem_append_right _ h) hr1) (I.lin.stay s1 fun _ h ↦ List.mem_append_left _ h) hE (h.imp (fun h ↦ ⟨h.1, h.2, r1, r2, s1.word (os := [480]) rfl (.head _) I.stop⟩) id)
  have ne1 : ∀ {lf : Leaf} {st1 : MachineState}, lf.Holds (findT.envAt X.k (gh X.c vs) st.data) X.k st1 → (SBool.not (.cmp .eq .W64 (.var 20) (.var 29))).eval (findT.envAt X.k (gh X.c vs) st.data) = decide (¬(X.es t)[j].1 = p.1) := fun _ ↦ by
    subst hW0
    rw [Bool.eq_iff_iff]
    ev
    exact not_congr (num_eq (by omega) hpb.1)
  have ne2 : ∀ {lf : Leaf} {st1 : MachineState}, lf.Holds (findT.envAt X.k (gh X.c vs) st.data) X.k st1 → (SBool.not (.cmp .eq .W64 (.var 21) (.var 30))).eval (findT.envAt X.k (gh X.c vs) st.data) = decide (¬(X.es t)[j].2.1 = p.2.1) := fun _ ↦ by
    subst hW0
    rw [Bool.eq_iff_iff]
    ev
    exact not_congr (num_eq (by omega) hpb.2)
  have hk' := hk
  have B := I.bld
  refine form_walk (A := findT) (vs := vs) (rs := [(off e.ptr (40 * j), 40)]) (bs := [(192, 16)])
    G hk I.bld.body.rbp wFind (by subst hW0; rfl) ⟨win_seen G hk hbo hb1 (by decide), trivial⟩ ⟨trivial, trivial⟩ hpc rfl (by subst hW0; exact ⟨hax, h13, hcx, hdx, he.r12, he.r14, he.r15, I.rbx, trivial⟩)
    (by subst hW0; exact ⟨hW 0 (by decide), hW 1 (by decide), hW 2 (by decide), hW 3 (by decide), hW 4 (by decide), frame_in G.H rfl (.of he.low.1 rfl), frame_in G.H rfl (.of he.low.2 rfl), frame_in G.H rfl (.of I.stop rfl), trivial⟩) trivial
    (by subst hW0; exact ⟨by ev, trivial⟩)
    (fun _ h ↦ by cases h) rfl (by decide) ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ I.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩,
      ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩,
      ⟨8, [], depth X.c.m0, by omega, .inr ⟨1, 0, 40, (e.ptr, 40 * e.cap.toNat), 40 * j, 40, by decide +kernel, hbo, by subst hW0; rfl, hb1, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩,
      ⟨8, [], depth X.c.m0, by omega, .inr ⟨1, 0, 40, (e.ptr, 40 * e.cap.toNat), 40 * j, 40, by decide +kernel, hbo, by subst hW0; rfl, hb1, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩, trivial⟩
  · have e1 := (ne1 hl).symm.trans hl.2.1.2.1
    refine .done _ (.inl ((skip _ _ (by decide +kernel) hl hr1 k1 s1 (fun h ↦ of_decide_eq_true e1 h.1) (.inl ⟨hl.2.2, ?_⟩)).imp id .inl))
    subst hW0; have c := hl.2.1.1; ev at c; exact c
  · have e1 := (ne1 hl).symm.trans hl.2.1.2.1
    refine .done _ (.inl ((skip _ _ (by decide +kernel) hl hr1 k1 s1 (fun h ↦ of_decide_eq_true e1 h.1) (.inr ⟨hl.2.2, ?_⟩)).imp id .inl))
    subst hW0; have c := hl.2.1.1; ev at c; exact c
  · have e1 := (ne2 hl).symm.trans hl.2.1.2.1
    refine .done _ (.inl ((skip _ _ (by decide +kernel) hl hr1 k1 s1 (fun h ↦ of_decide_eq_true e1 h.2) (.inl ⟨hl.2.2, ?_⟩)).imp id .inl))
    subst hW0; have c := hl.2.1.1; ev at c; exact c
  · have e1 := (ne2 hl).symm.trans hl.2.1.2.1
    refine .done _ (.inl ((skip _ _ (by decide +kernel) hl hr1 k1 s1 (fun h ↦ of_decide_eq_true e1 h.2) (.inr ⟨hl.2.2, ?_⟩)).imp id .inl))
    subst hW0; have c := hl.2.1.1; ev at c; exact c
  · have e1 := (ne1 hl).symm.trans hl.2.1.2.2.1
    have e2 := (ne2 hl).symm.trans hl.2.1.2.1
    refine .done _ (.inl (.inr (.inr (hit _ _ (by decide +kernel) hl hr1 k1 (s1 _ others_sub (not_others hk bm)) q1 ⟨not_not.mp (of_decide_eq_false e1), not_not.mp (of_decide_eq_false e2)⟩ (.inl ⟨hl.2.2, ?_⟩)))))
    subst hW0; have c := hl.2.1.1; ev at c; exact fun h ↦ c ((BitVec.add_comm _ _).trans h)
  · have e1 := (ne1 hl).symm.trans hl.2.1.2.2.1
    have e2 := (ne2 hl).symm.trans hl.2.1.2.1
    refine .done _ (.inl (.inr (.inr (hit _ _ (by decide +kernel) hl hr1 k1 (s1 _ others_sub (not_others hk bm)) q1 ⟨not_not.mp (of_decide_eq_false e1), not_not.mp (of_decide_eq_false e2)⟩ (.inr ⟨hl.2.2, ?_⟩)))))
    subst hW0; have c := hl.2.1.1; ev at c; exact (BitVec.add_comm _ _).trans c

/-- **The new edge is written** (204). -/
theorem place_turn {p : Nat × Nat × E} (hp : X.es (t + 1) = addEdge (X.es t) p) (C : Place X t σ' v e p st) : Goes X (ProdNext X (t + 1)) st := by
  obtain ⟨hpc, hax, I, he, hmiss, h13, hroom⟩ := C
  have hk := I.kept G
  have hel := (es_facts G t).2
  have hpl := G.sizes.2.2.2.2
  have hsz := I.edges.buf.size
  have bm : (e.ptr, 40 * e.cap.toNat) ∈ e.block 40 := by rw [block_pos (by omega)]; exact List.mem_singleton_self _
  have hbo : (e.ptr, 40 * e.cap.toNat) ∈ v.block 32 ++ e.block 40 ++ X.rest := List.mem_append_left _ (List.mem_append_right _ bm)
  have hb1 : 40 * (X.es t).length + 40 ≤ 40 * e.cap.toNat := by omega
  have ht := I.lt
  have hpb := he.lt
  generalize hW0 : ([off e.ptr (40 * (X.es t).length), 0, 0, 0, 0, 0, e.ptr, BitVec.ofNat 64 (X.es t).length, 0, 0, BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2.1, limb p.2.2 0, limb p.2.2 1, limb p.2.2 2, off X.b.prods (40 * t), off X.b.prods (40 * X.t.prods.length)] : List (BitVec 64)) = vs
  have key : ∀ (lf : Leaf) (st1 : MachineState), (regsAt lf.S [(.rax, .var 25), (.rbx, .bin .add .W64 (.lit 40) (.var 34))] && fwsAt newPutT lf.S [(1552, .bin .add .W64 (.var 26) (.lit 1))] &&
      wordsAt newPutT lf.S 1 [(0, .var 29), (8, .var 30), (16, .var 31), (24, .var 32), (32, .var 33)]) = true →
      lf.Holds (newPutT.envAt X.k (gh X.c vs) st.data) X.k st1 → Reaches X.s0 st1 → KeptC X.c (depth X.c.m0) σ' X.lines (v.block 32 ++ e.block 40 ++ X.rest) st1.data →
      Stay X.c [(1552, 1560)] (v.block 32 ++ X.rest) st.data st1.data → (∀ i < 40 * e.cap.toNat, (i < 40 * (X.es t).length + 0 ∨ 40 * (X.es t).length + 40 ≤ i) → st1.data.dmem.get? (off e.ptr i) = st.data.dmem.get? (off e.ptr i)) →
      ((st1.pc = Host.addrOf (X.k + 217) ∧ off X.b.prods (40 * t) + 40#64 ≠ off X.b.prods (40 * X.t.prods.length)) ∨ (st1.pc = Host.addrOf (X.k + 261) ∧ off X.b.prods (40 * t) + 40#64 = off X.b.prods (40 * X.t.prods.length))) →
      ProdNext X (t + 1) st1 := fun lf st1 ok hl hr1 k1 s1 q1 h ↦ by
    subst hW0
    simp only [Bool.and_eq_true] at ok
    obtain ⟨r1, r2, -⟩ := leaf_regs hl ok.1.1
    obtain ⟨z1, -⟩ := leaf_fws G.H rfl hl ok.1.2
    obtain ⟨w0, w1, w2, w3, w4, -⟩ := leaf_words hl ok.2 (b := off e.ptr (40 * (X.es t).length)) (n := 40) rfl
    ev at r1 r2 z1 w0 w1 w2 w3 w4
    have r2 := r2.trans (BitVec.add_comm _ _)
    have hE : EdgesAt X e (X.es (t + 1)) st1.data := by
      rw [hp, show p = (p.1, p.2.1, p.2.2) from rfl, addEdge_none fun i hi ↦ hmiss i hi]
      refine ⟨⟨s1.word (os := [1536]) (by decide +kernel) (.head _) I.edges.hdr.1, s1.word (os := [1544]) (by decide +kernel) (.head _) I.edges.hdr.2⟩, ?_, I.edges.buf.push hroom (fun i hi hx ↦ q1 i hi (by omega)) fun i hi ↦ ?_⟩
      · rw [List.length_append]
        rwa [← BitVec.ofNat_add, ofNat_word (by omega)] at z1
      · interval_cases i
        exacts [at_place w0 (by omega), at_place w1 (by omega), at_place w2 (by omega), at_place w3 (by omega), at_place w4 (by omega)]
    exact prod_next G ht (I.bld.step G s1 (by rwa [List.append_assoc _ X.P.tabs]) (fun _ h ↦ List.mem_append_right _ h) hr1) (I.lin.stay s1 fun _ h ↦ List.mem_append_left _ h) hE (h.imp (fun h ↦ ⟨h.1, h.2, r1, r2, s1.word (os := [480]) (by decide +kernel) (.head _) I.stop⟩) id)
  refine form_walk (A := newPutT) (vs := vs) (rs := [(off e.ptr (40 * (X.es t).length), 40)]) (bs := [(192, 16)])
    G hk I.bld.body.rbp wNewPut (by subst hW0; rfl) ⟨win_seen G hk hbo hb1 (by decide), trivial⟩ ⟨trivial, trivial⟩ hpc rfl (by subst hW0; exact ⟨hax, h13, he.r12, he.r14, he.r15, I.rbx, trivial⟩)
    (by subst hW0; exact ⟨frame_in G.H rfl (.of he.low.1 rfl), frame_in G.H rfl (.of he.low.2 rfl), frame_in G.H rfl (.of I.stop rfl), trivial⟩) trivial
    (by subst hW0; exact ⟨by ev; rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]; exact off_congr (by omega), trivial⟩)
    (fun _ h ↦ by cases h) rfl (by decide) ⟨trivial, trivial, trivial⟩ I.bld.reach
    ⟨⟨8, [(1552, 1560)], depth X.c.m0, by omega, .inr ⟨1, 0, 40, (e.ptr, 40 * e.cap.toNat), 40 * (X.es t).length, 40, by decide +kernel, hbo, by subst hW0; rfl, hb1, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩,
      ⟨8, [(1552, 1560)], depth X.c.m0, by omega, .inr ⟨1, 0, 40, (e.ptr, 40 * e.cap.toNat), 40 * (X.es t).length, 40, by decide +kernel, hbo, by subst hW0; rfl, hb1, le_rfl, fun st1 hl hr1 k1 s1 q1 ↦ ?_⟩⟩, trivial⟩
  · refine .done _ (.inl (key _ _ (by decide +kernel) hl hr1 k1 (s1 _ others_sub (not_others hk bm)) q1 (.inr ⟨hl.2.2, ?_⟩)))
    subst hW0; have c := hl.2.1.1; ev at c; exact (BitVec.add_comm _ _).trans c
  · refine .done _ (.inl (key _ _ (by decide +kernel) hl hr1 k1 (s1 _ others_sub (not_others hk bm)) q1 (.inl ⟨hl.2.2, ?_⟩)))
    subst hW0; have c := hl.2.1.1; ev at c; exact fun h ↦ c ((BitVec.add_comm _ _).trans h)

omit G [Host] in
public theorem block_sub : (((callsIn tableCode 0 tableCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains ProverX64V3Clmul.Execute.ExecOnce.blockGrowOneSym = true := by
  set_option maxRecDepth 100000 in decide +kernel

/-- **The pair is new** (253). -/
theorem fresh_turn (F : Callees X Sm Sr) {p : Nat × Nat × E} (hp : X.es (t + 1) = addEdge (X.es t) p) (C : Fresh X t σ' v e p st) : Goes X (ProdNext X (t + 1)) st := by
  obtain ⟨hpc, hax, I, he, hmiss, h13⟩ := C
  have hk := I.kept G
  have hel := (es_facts G t).2
  have hpl := G.sizes.2.2.2.2
  have hle := I.edges.buf.le
  refine form_walk (A := newT) (vs := [0, 0, 0, 0, 0, 0, e.ptr, BitVec.ofNat 64 (X.es t).length, 0, 0, BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2.1, 0, 0, limb p.2.2 2, off X.b.prods (40 * t), 0, e.cap]) (rs := []) (bs := [])
    G hk I.bld.body.rbp wNew rfl trivial trivial hpc rfl ⟨hax, h13, he.r12, he.r14, he.r15, I.rbx, trivial⟩ ⟨frame_in G.H rfl (.of I.edges.hdr.1 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, rfl, trivial⟩ I.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨0, [], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := leaf_regs hl (l := [(.rax, .var 25), (.rbx, .var 34), (.r12, .var 29), (.r14, .var 30), (.r15, .var 33), (.r13, .var 26)]) (by decide +kernel)
    obtain ⟨c, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 r5 r6 c
    exact place_turn G hp ⟨hl.2.2, r1, I.quiet G s1 k1 hr1 r2, he.stay s1 r3 r4 r5, hmiss, r6, Nat.lt_of_le_of_ne hle fun x ↦ c (by rw [x, BitVec.ofNat_toNat, BitVec.setWidth_eq])⟩
  · obtain ⟨r2, r3, r4, r5, r6, -⟩ := leaf_regs hl (l := [(.rbx, .var 34), (.r12, .var 29), (.r14, .var 30), (.r15, .var 33), (.r13, .var 26)]) (by decide +kernel)
    have d5 := tmpl_reg hl (show wNew.S1.reg .rdi = some (.ptr 0 1544) by decide +kernel)
    obtain ⟨c, -⟩ := hl.2.1
    ev at r2 r3 r4 r5 r6 c
    have hfull : (X.es t).length = e.cap.toNat := by rw [← c, ofNat_word (by omega)]
    have al : ∀ b ∈ e.block 40, b ∈ v.block 32 ++ e.block 40 ++ X.rest := fun _ h ↦ List.mem_append_left _ (List.mem_append_right _ h)
    have E1 := I.edges.stay s1 al
    refine grow_step (o := 1536) G.H F.block F.rest k1 hl.2.2.1 (d5.trans (frame_ptr G.H rfl 1536)) (by decide) E1.hdr.1 E1.hdr.2 (by unfold GrowFits; omega) hr1
      (fun st2 hr2 hab ↦ .inr (refused_sub block_sub hr1 hl.2.2.1 hr2 hab)) fun st2 σ2 e2 k2 a2 x1 x2 x3 x4 x5 x6 ↦ ?_
    have s2 : Stay X.c _ (v.block 32 ++ X.rest) st.data st2.data := s1.trans (Stay.after a2) others_sub
    have g := fun {r u} (hc : calleeSaved r = true) (h : reg st1.data r = u) ↦ (a2.regs r hc).trans h
    have hpos2 : 0 < e2.cap.toNat := by omega
    have hb2 : Buf st2.data.dmem e2 5 edgeR (X.es t) :=
      E1.buf.grown hle (by omega) x4 (ptr_ne (s := 40) k2 hpos2 fun b hx ↦ List.mem_append_left _ (List.mem_append_right _ hx)) x5 x6
    have I2 : InProds X t σ2 v e2 st2 := ⟨I.bld.step G s2 (by rwa [List.append_assoc _ X.P.tabs]) (fun _ h ↦ List.mem_append_right _ h) a2.reach, I.lin.stay s2 fun _ h ↦ List.mem_append_left _ h,
      ⟨⟨x1, x2⟩, (Stay.after a2).word (os := [1552]) (by decide +kernel) (.head _) E1.len, hb2⟩, I.lt, g rfl r2, s2.word (os := [480]) (by decide +kernel) (.head _) I.stop⟩
    have he2 : HasEdge X p st2.data := he.stay s2 (g rfl r3) (g rfl r4) (g rfl r5)
    refine form_walk (A := newGrownT) (vs := [0, 0, 0, 0, 0, 0, e2.ptr, BitVec.ofNat 64 (X.es t).length, 0, 0, BitVec.ofNat 64 p.1, BitVec.ofNat 64 p.2.1, 0, 0, limb p.2.2 2, off X.b.prods (40 * t)]) (rs := []) (bs := [])
      G k2 I2.bld.body.rbp wNewGrown rfl trivial trivial (a2.pc.trans hl.2.2.2) rfl ⟨g rfl r6, he2.r12, he2.r14, he2.r15, I2.rbx, trivial⟩ ⟨frame_in G.H rfl (.of x2 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial⟩ a2.reach
      ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st3 hl3 hr3 k3 s3 ↦ ?_⟩⟩, trivial⟩
    obtain ⟨z1, z2, z3, z4, z5, z6, -⟩ := leaf_regs hl3 (l := [(.rax, .var 25), (.rbx, .var 34), (.r12, .var 29), (.r14, .var 30), (.r15, .var 33), (.r13, .var 26)]) (by decide +kernel)
    exact place_turn G hp ⟨hl3.2.2, z1, I2.quiet G s3 k3 hr3 z2, he2.stay s3 z3 z4 z5, hmiss, z6, by omega⟩

/-- **The search.** -/
theorem seek_loop (F : Callees X Sm Sr) {p : Nat × Nat × E} (hp : X.es (t + 1) = addEdge (X.es t) p) (C : Seek X t j σ' v e p st) : Goes X (ProdNext X (t + 1)) st :=
  (loop_down (Inv := fun n st ↦ ∃ j, n = (X.es t).length - j ∧ Seek X t j σ' v e p st) (Q := fun st' ↦ (Fresh X t σ' v e p st' ∨ ProdNext X (t + 1) st') ∨ TableRefused X.k X.s0 st') (fun n st ⟨j, hn, C⟩ ↦ (seek_turn G hp C).mono fun _ hx ↦ by
    rcases hx with (C2 | hx) | hx
    · exact .inl ⟨(X.es t).length - (j + 1), by have := C.lt; omega, j + 1, rfl, C2⟩
    · exact .inr (.inl hx)
    · exact .inr (.inr hx)) ((X.es t).length - j) st ⟨j, rfl, C⟩).bind fun st' hx ↦ by
    rcases hx with (C2 | hx) | hx
    · exact fresh_turn G F hp C2
    · exact .done _ (.inl hx)
    · exact .done _ (.inr hx)

/-- **All products.** -/
theorem prod_loop (F : Callees X Sm Sr) (C : ProdCut X t σ' v e st) : Goes X (fun st' ↦ ∃ σ' v e, EdgesIn X σ' v e st') st :=
  (loop_down (Inv := fun n st ↦ ∃ t σ' v e, n = X.t.prods.length - t ∧ ProdCut X t σ' v e st) (fun n st ⟨t, σ', v, e, hn, C⟩ ↦ (prod_read G C).bind fun st1 hx ↦ by
    have ht := C.inp.lt
    have hp : X.es (t + 1) = addEdge (X.es t) (edgeOf (X.t.prods.getD t default)) := by rw [es_succ ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl
    refine Eventually.mono (hx.elim (fresh_turn G F hp) (seek_loop G F hp)) fun _ hx ↦ ?_
    rcases hx with (⟨σ2, v2, e2, C2⟩ | hx) | hx
    · exact .inl ⟨X.t.prods.length - (t + 1), by omega, t + 1, σ2, v2, e2, rfl, C2⟩
    · exact .inr (.inl hx)
    · exact .inr (.inr hx)) (X.t.prods.length - t) st ⟨t, σ', v, e, rfl, C⟩)

/-- **The edges** (185 to 261). -/
public theorem edges_part (F : Callees X Sm Sr) (C : LinDone X σ' v st) : Goes X (fun st' ↦ (∃ σ' v e, EdgesIn X σ' v e st') ∨ ∃ σ' v e, NoEdges X σ' v e st') st := by
  obtain ⟨hpc, B, hc, hp, hb, h14⟩ := C
  have hk := B.kept G
  have hpl := G.sizes.2.2.2.2
  obtain ⟨-, ⟨⟨cap, -, u1, u2, -⟩, -⟩, -⟩ := G.at
  have len := (linOf_length X.t.coeffs).trans_lt G.sizes.2.2.1
  rw [off_off] at u1 u2
  have he : ∀ {d : DataMem}, Buf d ⟨0, 8⟩ 5 edgeR (X.es 0) := .nil rfl rfl
  have pw : ByteWord st.data.dmem (X.recd + BitVec.ofNat 64 32) 8 X.b.prods := by
    have := G.recd_word hk u1 (by decide)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  refine form_walk (A := edge0T) (vs := [X.recd, BitVec.ofNat 64 (linOf X.t.coeffs).length, X.b.prods, BitVec.ofNat 64 X.t.prods.length]) (rs := [(X.recd, 96)]) (bs := []) G hk B.body.rbp wEdge0 rfl ⟨(G.recd_seen hk).1, trivial⟩ ⟨trivial, trivial⟩ hpc rfl
    ⟨h14, trivial⟩ ⟨frame_in G.H rfl (.of B.base.inp (congrArg BitVec.toNat (add_ofInt_zero _))), pw, G.recd_word hk u2 (by decide), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ B.reach
    ⟨⟨8, [(1536, 1560), (96, 104), (1152, 1176)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [(1536, 1560), (96, 104), (480, 488)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · obtain ⟨w1, w2, w3, w4, w5, w6, w7, -⟩ := leaf_fws G.H rfl hl (l := [(1536, .lit 0), (1544, .lit 8), (1552, .lit 0), (96, .var 20), (1152, .lit 0), (1160, .lit 8), (1168, .lit 0)]) (by decide +kernel)
    obtain ⟨r1, -⟩ := leaf_regs hl (l := [(.r14, .var 20)]) (by decide +kernel)
    obtain ⟨c, -⟩ := hl.2.1
    ev at r1 w4 c
    rw [ofNat_word (by omega)] at w4
    have h0 := (num_eq (by omega) (by decide)).mp c
    have hL : LinHeld X v st1.data := ⟨s1.word (os := [1408]) (by decide +kernel) (.head _) hc, s1.word (os := [544]) (by decide +kernel) (.head _) hp, w4, hb.same fun b hx ↦ s1.blocks.same (List.mem_append_left _ (List.mem_append_left _ hx)) le_rfl⟩
    refine .done _ (.inl (.inr ⟨σ', v, ⟨0, 8⟩, hl.2.2, B.step G s1 (by rw [show (⟨0, 8⟩ : VecHdr).block 40 = [] from rfl, List.append_nil]; exact k1) rest_sub hr1, hL, ⟨w1, w2⟩, by decide, ⟨⟨w5, w6⟩, w7⟩, ?_, r1⟩))
    rw [List.length_eq_zero_iff.mp h0]; rfl
  · obtain ⟨w1, w2, w3, w4, w5, -⟩ := leaf_fws G.H rfl hl (l := [(1536, .lit 0), (1544, .lit 8), (1552, .lit 0), (96, .var 20), (480, .bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 22) (.lit 4))) (.lit 8)))]) (by decide +kernel)
    obtain ⟨r1, r2, -⟩ := leaf_regs hl (l := [(.rax, .lit 8), (.rbx, .var 21)]) (by decide +kernel)
    obtain ⟨c, -⟩ := hl.2.1
    ev at r1 r2 w4 w5 c
    rw [ofNat_word (by omega)] at w4
    have h0 : ¬X.t.prods.length = 0 := fun h ↦ c (by rw [h])
    have hL : LinHeld X v st1.data := ⟨s1.word (os := [1408]) (by decide +kernel) (.head _) hc, s1.word (os := [544]) (by decide +kernel) (.head _) hp, w4, hb.same fun b hx ↦ s1.blocks.same (List.mem_append_left _ (List.mem_append_left _ hx)) le_rfl⟩
    have e40 : X.b.prods + (BitVec.ofNat 64 X.t.prods.length + BitVec.ofNat 64 X.t.prods.length * BitVec.ofNat 64 4) * BitVec.ofNat 64 8 = off X.b.prods (40 * X.t.prods.length) := by
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]; exact off_congr (by omega)
    rw [e40] at w5
    exact (prod_loop G F (t := 0) (σ' := σ') (v := v) (e := ⟨0, 8⟩) ⟨hl.2.2, r1, B.step G s1 (by rw [show (⟨0, 8⟩ : VecHdr).block 40 = [] from rfl, List.append_nil]; exact k1) rest_sub hr1, hL, ⟨⟨w1, w2⟩, w3, he⟩, by omega, r2.trans off_zero.symm, w5⟩).mono
      fun _ hx ↦ hx.imp .inl id

#guard_axioms edges_part


end

end

end ProverAsm.Bus.X64.Table.Prove.Form
