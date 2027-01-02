module

public import ProverAsm.Bus.X64.Table.Prove.Form.Count
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Ev
import ProverAsm.Bus.X64.Table.Prove.Form.GroupWalks
import all ProverAsm.Bus.X64.Table.Prove.Form.GroupWalks
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A turn of the groups: the left factor (407 to 505)

`best_part`: from `Counted` to `Found`, where R8 is the last column of the greatest degree. With nine columns or more the code compares eight at a time (428 to 496 or 505): `EightCut` and `BestCut` are the two ends of that part, and it is a premise here (`EightOk`, which `Eight` proves).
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

/-- **What a turn has after the count**: the counts at `p`, the edges, and the words that hold their number and that of the groups. -/
structure Turn [Host] (X : Ctx) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (st : MachineState) : Prop where
  grp : Grp X [(p, 8 * X.n)] σ' v e gv rv gs st
  left : Left X gs es
  some : es ≠ []
  buf : Buf st.data.dmem e 5 edgeR es
  cnt : CountsAt X p es st.data
  e224 : FW X.c st.data 224 e.ptr.toNat
  e32 : FW X.c st.data 32 gs.length
  e384 : FW X.c st.data 384 es.length

/-- **Nine columns or more** (428). -/
structure EightCut [Host] (X : Ctx) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 428)
  turn : Turn X σ' p v e gv rv gs es st
  nine : 9 ≤ X.n
  rax : reg st.data .rax = BitVec.ofNat 64 (degrees es 0)
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.n
  rsi : reg st.data .rsi = BitVec.ofNat 64 (X.n - 1)
  rdi : reg st.data .rdi = BitVec.ofNat 64 ((X.n - 1) / 8 * 8)

/-- **Before column `j`** (496): `b` is the best so far, and with the columns from `j` on it gives the model's. -/
structure BestCut [Host] (X : Ctx) (j b : Nat) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 496)
  turn : Turn X σ' p v e gv rv gs es st
  lt : j < X.n
  best : (List.range' j (X.n - j)).foldl (amStep (degrees es)) b = argmaxLast (degrees es) X.n
  rax : reg st.data .rax = BitVec.ofNat 64 (degrees es b)
  r8 : reg st.data .r8 = BitVec.ofNat 64 b
  rcx : reg st.data .rcx = BitVec.ofNat 64 j
  rsi : reg st.data .rsi = p
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.n

/-- **The left factor is found** (505). -/
structure Found [Host] (X : Ctx) (σ' : RtState) (p : BitVec 64) (v e gv : VecHdr) (rv : List VecHdr) (gs : List (Nat × Lin)) (es : List (Nat × Nat × E)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (X.k + 505)
  turn : Turn X σ' p v e gv rv gs es st
  r8 : reg st.data .r8 = BitVec.ofNat 64 (argmaxLast (degrees es) X.n)

/-- **The vector part**, from nine columns on: it comes to the columns that are left, or to the end. -/
def EightOk [Host] (X : Ctx) : Prop := ∀ {σ' p v e gv rv gs es st}, EightCut X σ' p v e gv rv gs es st →
  Eventually (step1 Host.exe) (fun st' ↦ (∃ j b, BestCut X j b σ' p v e gv rv gs es st') ∨ Found X σ' p v e gv rv gs es st') st

end

section
variable [Host] {X : Ctx} {σ' σ'' : RtState} {st st' : MachineState} {v e gv : VecHdr} {rv : List VecHdr} {gs : List (Nat × Lin)} {es : List (Nat × Nat × E)} {j b : Nat} {L : List (Nat × Nat)} {p : BitVec 64}

/-- **A turn's state across a step that writes the frame alone.** -/
public theorem Turn.quiet (G : Good X) (T : Turn X σ' p v e gv rv gs es st) (s : Stay X.c L ([(p, 8 * X.n)] ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) st.data st'.data)
    (hk : KeptC X.c (depth X.c.m0) σ' X.lines ([(p, 8 * X.n)] ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1) st'.data) (hr : Reaches X.s0 st') (h1 : clearAll L baseOs = true := by decide +kernel) (h2 : clearAll L grpOs = true := by decide +kernel)
    (h3 : clearAll L [192, 224, 32, 384] = true := by decide +kernel) : Turn X σ' p v e gv rv gs es st' :=
  ⟨T.grp.step G s hk grp_sub hr h1 h2, T.left, T.some, T.buf.same fun b h ↦ s.blocks.same (edge_sub b h) le_rfl, ⟨s.word h3 (by decide) T.cnt.ptr, T.cnt.ws.same ((s.blocks.same (.head _) le_rfl).head le_rfl)⟩,
    s.word h3 (by decide) T.e224, s.word h3 (by decide) T.e32, s.word h3 (by decide) T.e384⟩

section
variable (G : Good X)
include G

/-- **A column is compared** (496). -/
theorem best_turn (C : BestCut X j b σ' p v e gv rv gs es st) : Eventually (step1 Host.exe) (fun st' ↦ (∃ b', BestCut X (j + 1) b' σ' p v e gv rv gs es st') ∨ Found X σ' p v e gv rv gs es st') st := by
  obtain ⟨hpc, T, hj, hbest, hax, h8, hcx, hsi, hbx⟩ := C
  have hk := T.grp.bld.kept G
  obtain ⟨-, hn0, hn, -⟩ := G.sizes
  have hel := T.left.small.1
  have d1 := deg_le es j
  have d2 := deg_le es b
  have hpo : (p, 8 * X.n) ∈ [(p, 8 * X.n)] ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := .head _
  have hstep : (List.range' (j + 1) (X.n - (j + 1))).foldl (amStep (degrees es)) (amStep (degrees es) b j) = argmaxLast (degrees es) X.n := by
    rw [← hbest, show X.n - j = X.n - (j + 1) + 1 by omega, List.range'_succ, List.foldl_cons]
  have hax' : (if ¬(BitVec.ofNat 64 (degrees es b)).toNat < (BitVec.ofNat 64 (degrees es j)).toNat ∧ ¬BitVec.ofNat 64 (degrees es b) = BitVec.ofNat 64 (degrees es j) then BitVec.ofNat 64 (degrees es b) else BitVec.ofNat 64 (degrees es j)) =
      BitVec.ofNat 64 (degrees es (amStep (degrees es) b j)) := by
    simp only [ofNat_word (show degrees es b < 2 ^ 64 by omega), ofNat_word (show degrees es j < 2 ^ 64 by omega), num_eq (show degrees es b < 2 ^ 64 by omega) (show degrees es j < 2 ^ 64 by omega)]
    unfold amStep
    by_cases h : degrees es b ≤ degrees es j
    · rw [ite_eq_right (by omega), ite_eq_left h]
    · rw [ite_eq_left (by omega), ite_eq_right h]
  have h8' : (if (BitVec.ofNat 64 (degrees es b)).toNat < (BitVec.ofNat 64 (degrees es j)).toNat ∨ BitVec.ofNat 64 (degrees es b) = BitVec.ofNat 64 (degrees es j) then BitVec.ofNat 64 j else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (amStep (degrees es) b j) := by
    simp only [ofNat_word (show degrees es b < 2 ^ 64 by omega), ofNat_word (show degrees es j < 2 ^ 64 by omega), num_eq (show degrees es b < 2 ^ 64 by omega) (show degrees es j < 2 ^ 64 by omega)]
    unfold amStep
    by_cases h : degrees es b ≤ degrees es j
    · rw [ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h]
  refine form_walk (A := bestT) (vs := [off p (8 * j), BitVec.ofNat 64 (degrees es j), BitVec.ofNat 64 (degrees es b), BitVec.ofNat 64 b, BitVec.ofNat 64 j, 0, 0, p, BitVec.ofNat 64 X.n]) (rs := [(off p (8 * j), 8)]) (bs := [])
    G hk T.grp.bld.body.rbp wBest rfl ⟨win_seen G hk hpo (by simp only; omega) (by decide), trivial⟩ ⟨trivial, trivial⟩ hpc rfl ⟨hbx, hax, h8, hcx, hsi, trivial⟩ ⟨at_zero (T.cnt.ws j hj), trivial⟩ trivial
    ⟨by ev; rw [← BitVec.ofNat_mul]; exact off_congr (by omega), trivial⟩ (fun _ h ↦ by cases h) rfl rfl ⟨trivial, trivial, trivial⟩ T.grp.bld.reach
    ⟨⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  all_goals
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .ite (.and (.not (.cmp .ult .W64 (.var 21) (.var 20))) (.not (.cmp .eq .W64 (.var 21) (.var 20)))) (.var 21) (.var 20)),
      (.r8, .ite (.or (.cmp .ult .W64 (.var 21) (.var 20)) (.cmp .eq .W64 (.var 21) (.var 20))) (.var 23) (.var 22)), (.rcx, .bin .add .W64 (.var 23) (.lit 1)), (.rsi, .var 26), (.rbx, .var 27)]) (by decide +kernel)
    obtain ⟨c1, -⟩ := hl.2.1
    ev at r1 r2 r3 r4 r5 c1
    rw [← BitVec.ofNat_add, num_eq (by omega) (by omega)] at c1
  · exact .done _ (.inl ⟨_, hl.2.2, T.quiet G s1 k1 hr1, by omega, hstep, r1.trans hax', r2.trans h8', r3.trans (by word), r4, r5⟩)
  · rw [show X.n - (j + 1) = 0 by omega] at hstep
    exact .done _ (.inr ⟨hl.2.2, T.quiet G s1 k1 hr1, (r2.trans h8').trans (congrArg _ hstep)⟩)

theorem best_loop (C : BestCut X j b σ' p v e gv rv gs es st) : Eventually (step1 Host.exe) (Found X σ' p v e gv rv gs es) st :=
  loop_down (Inv := fun n st ↦ ∃ j b, n = X.n - j ∧ BestCut X j b σ' p v e gv rv gs es st) (fun n st ⟨j, b, hn, C⟩ ↦ (best_turn G C).mono fun _ hx ↦ hx.imp (fun ⟨b', C2⟩ ↦ ⟨X.n - (j + 1), by have := C.lt; omega, j + 1, b', rfl, C2⟩) id)
    (X.n - j) st ⟨j, b, rfl, C⟩

/-- **The left factor** (407 to 505). -/
public theorem best_part (h8 : EightOk X) (C : Counted X σ' p v e gv rv gs es st) : Eventually (step1 Host.exe) (Found X σ' p v e gv rv gs es) st := by
  obtain ⟨hpc, g, hL, hs, hb, hc, h224, h15, hbx, h12⟩ := C
  have hk := g.bld.kept G
  obtain ⟨-, hn0, hn, -⟩ := G.sizes
  have hel := hL.small
  have hpo : (p, 8 * X.n) ∈ [(p, 8 * X.n)] ++ grpBlocks v e gv rv ++ X.P.tabs ++ X.pv.block 1 := .head _
  have hc0 := hc.ws 0 hn0
  have o0 : off p (8 * 0) = p := BitVec.add_zero p
  rw [o0] at hc0
  refine form_walk (A := best0T) (vs := [p, BitVec.ofNat 64 (degrees es 0), 0, 0, 0, 0, 0, 0, BitVec.ofNat 64 X.n, 0, BitVec.ofNat 64 gs.length, BitVec.ofNat 64 es.length, BitVec.ofNat 64 (X.n - 1), BitVec.ofNat 64 X.n + BitVec.ofNat 64 18446744073709551614, BitVec.ofNat 64 ((X.n - 1) / 8 * 8)])
    (rs := [(p, 8)]) (bs := []) G hk g.bld.body.rbp wBest0 rfl ⟨by have := win_seen G hk hpo (a := 0) (n := 8) (by simp only; omega) (by decide); rwa [off_zero] at this, trivial⟩ ⟨trivial, trivial⟩ hpc rfl
    ⟨hbx, h12, h15, trivial⟩ ⟨at_zero hc0, frame_in G.H rfl (.of hc.ptr (congrArg BitVec.toNat (add_ofInt_zero _))), frame_in G.H rfl (.of g.n1 rfl), frame_in G.H rfl (.of g.n2 rfl), frame_in G.H rfl (.of g.n8.1 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) rfl rfl
    ⟨rfl, trivial, trivial, trivial, trivial⟩ g.bld.reach
    ⟨⟨0, [(32, 40), (384, 392)], depth X.c.m0 + 8, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [(32, 40), (384, 392)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩,
      ⟨8, [(32, 40), (384, 392)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, ⟨8, [(32, 40), (384, 392)], depth X.c.m0, by omega, .inl ⟨by decide +kernel, fun st1 hl hr1 k1 s1 ↦ ?_⟩⟩, trivial⟩
  · obtain ⟨c1, c2, -⟩ := hl.2.1
    ev at c1 c2
    rw [num_eq (by omega) (by decide)] at c2
    rw [BitVec.add_comm, num_dec (k := 2) rfl (by omega), ofNat_word (by omega), ofNat_word (by omega), num_eq (by omega) (by omega)] at c1
    omega
  all_goals
    obtain ⟨w1, w2, -⟩ := leaf_fws G.H rfl hl (l := [(32, .var 29), (384, .var 30)]) (by decide +kernel)
    ev at w1 w2
    rw [ofNat_word (by omega)] at w1 w2
    have T : Turn X σ' p v e gv rv gs es st1 := ⟨g.step G s1 k1 grp_sub hr1, hL, hs, hb.same fun b h ↦ s1.blocks.same (edge_sub b h) le_rfl, ⟨s1.word (os := [192]) (by decide +kernel) (.head _) hc.ptr, hc.ws.same ((s1.blocks.same (.head _) le_rfl).head le_rfl)⟩,
      s1.word (os := [224]) (by decide +kernel) (.head _) h224, w1, w2⟩
  · obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, r4, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.rbx, .var 27), (.rsi, .var 31), (.rdi, .var 33)]) (by decide +kernel)
    ev at c1
    rw [ofNat_word (by omega), show (9#64).toNat = 9 from rfl] at c1
    exact (h8 ⟨hl.2.2, T, by omega, r1, r2, r3, r4⟩).bind fun _ hx ↦ hx.elim (fun ⟨_, _, C2⟩ ↦ best_loop G C2) fun C2 ↦ .done _ C2
  · obtain ⟨c1, c2, c3, -⟩ := hl.2.1
    obtain ⟨r1, r2, r3, r4, r5, -⟩ := leaf_regs hl (l := [(.rax, .var 20), (.r8, .lit 0), (.rcx, .lit 1), (.rsi, .ptr 1 0), (.rbx, .var 27)]) (by decide +kernel)
    ev at c3 r4
    rw [num_eq (by omega) (by decide)] at c3
    exact best_loop G (j := 1) (b := 0) ⟨hl.2.2, T, by omega, argmax_scalar _ hn0, r1, r2, r3, r4, r5⟩
  · obtain ⟨c1, -⟩ := hl.2.1
    obtain ⟨r2, -⟩ := leaf_regs hl (l := [(.r8, .lit 0)]) (by decide +kernel)
    ev at c1
    rw [num_eq (by omega) (by decide)] at c1
    refine .done _ ⟨hl.2.2, T, ?_⟩
    rw [c1, ← argmax_scalar (degrees es) (n := 1) (by decide)]
    exact r2

#guard_axioms best_part

end

end

end ProverAsm.Bus.X64.Table.Prove.Form
