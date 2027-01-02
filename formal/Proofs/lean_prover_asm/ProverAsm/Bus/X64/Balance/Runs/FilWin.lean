module

public import ProverAsm.Bus.X64.Balance.Runs.FilPush
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The windows of a group in `leaf::prove_balance` (directives 1991 to 1958)

`win_end`: the delta is done (2164), and `filled` has window `j`'s block (1985), the delta or the clone of block `j + 1`. `windows`: all windows, to the end of the group (1958).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source addTerm)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt limbW_add filledOf filledOf_length filledOf_take_succ dts dts_all deltaOf nextOf)

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, pG_30, pG_31, pG_32, pG_33, pG_34, pG_35, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

public section

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ps fb dv q : BitVec 64 × Nat} {T ft : Nat → BitVec 64 × Nat} {own own1 X : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d1 m m' : MachineData} {σ' : RtState} {js : List Nat} {j : Nat} {fs : List LeafBlock} {b : LeafBlock}
  {R : MachineState → Prop}

/-- A loose block's words after code that left them. -/
theorem Loose.keep {o0 o1 : Nat} {r : Reg64} {L : List (Nat × Nat)} {O : List (BitVec 64 × Nat)} (h : Loose c b q o0 o1 r m) (hs : Stay c L O m m') (hO : ∀ x ∈ vb 48 q, x ∈ O) (hc : (clear L 64 32 && clear L o0 8 && clear L o1 8) = true) (ho : o0 ≤ 1000 ∧ o1 ≤ 1000) (hr : reg m' r = reg m r) : Loose c b q o0 o1 r m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨c0, c1⟩, c2⟩ := hc
  have f : ∀ {o v : Nat}, 64 ≤ o → o + 8 ≤ 64 + 32 → FW c m o v → FW c m' o v := fun h1 h2 h3 ↦ hs.fw h3 (clear_sub c0 h1 h2) (by omega)
  exact ⟨h.terms.move (Eqs.moved (hs.held (held_vb (b := q) (n := 48) hO h.le))), h.le, h.ok, ⟨f (by decide) (by decide) h.side.1, h.side.2⟩, ⟨f (by decide) (by decide) h.offset.1, h.offset.2⟩, ⟨f (by decide) (by decide) h.kappa.1, h.kappa.2⟩, ⟨f (by decide) (by decide) h.rows.1, h.rows.2⟩,
    hs.fw h.l0 c1 (by omega), hs.fw h.l1 c2 (by omega), hr.trans h.l2⟩

/-- A step that leaves `filled` and window `j`'s words. -/
theorem Aft.keep {X' : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} (h : Aft c bs buf own1 lines d1 js ps fb ft fs j X m) (hb : Body c σ' lines (X' ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) 0 m') (hs : Stay c L ((balancePs c.m0, 288) :: (lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1))) m m')
    (hc : (clear L 96 && clear L 160) = true) (hc' : clear L 2080 24 = true) (hc2 : (clear L 104 && clear L 608) = true) (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || gcL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : Aft c bs buf own1 lines d1 js ps fb ft fs j X' m' :=
  ⟨h.fil.keep hb hs hc hc' hL, hs.fw h.pair (Bool.and_eq_true_iff.mp hc2).1 (by decide), hs.fw h.left (Bool.and_eq_true_iff.mp hc2).2 (by decide)⟩

/-- **The clone is pushed** where there is room, and the delta freed (2224 to 1985). -/
theorem clone_store (C : GrpCtx k Sr c bs buf own1 d1 s0) (hL : FilLib c Sr) (h : Aft c bs buf own1 lines d1 js ps fb ft fs j (vb 48 q ++ vb 48 dv) st.data) (hr : fs.length < fb.2) (hl : Loose c b q 32 40 .r13 st.data) (ho : b.onto = false) (hsz : q.2 = b.terms.size) (hcap : FW c st.data 16 dv.2)
    (e15 : reg st.data .r15 = BitVec.ofNat 64 b.terms.size) (e14 : reg st.data .r14 = q.1) (ebx : reg st.data .rbx = dv.1) (e12 : reg st.data .r12 = BitVec.ofNat 64 fs.length) (ebp : reg st.data .rbp = 0) (hpc : st.pc = Host.addrOf (k + 2224)) (hs : Reaches s0 st)
    (cont : ∀ ft st', Aft c bs buf own1 lines d1 js ps fb ft (fs ++ [b]) j [] st'.data → st'.pc = Host.addrOf (k + 1985) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨z0, z1, z2, z3, z4⟩ := h.fil.hdr
  obtain ⟨σ1, hb⟩ := h.fil.held.body
  obtain ⟨hfm, hne⟩ := fb_ne hb (by omega)
  have hlt : ∀ b' : BitVec 64 × Nat, (∀ x ∈ vb 48 b', x ∈ vb 48 q ++ vb 48 dv) → 48 * b'.2 < 2 ^ 61 := fun b' hb' ↦ by
    by_cases h0 : b'.2 = 0
    · rw [h0]; decide
    · exact (ProverAsm.Whir.Open.own_live hb.call (List.mem_append_left _ (List.mem_append_left _ (hb' _ (vb_mem h0))))).2.2.2.1
  have hq := hlt q fun _ h ↦ List.mem_append_left _ h
  have hdv := hlt dv fun _ h ↦ List.mem_append_right _ h
  have W : Walk k c _ _ _ _ fmB _ _ := walkG free_symF (l := "free") (i := 2224) (rsN := [(19, 88)]) (regs := [(.r12, .var 20), (.r15, .var 21), (.r14, .var 22), (.r13, .var 23), (.rbp, .var 24), (.rbx, .var 25)]) (words := [Whir.Rec.Kit.fw 2088 (.var 26), Whir.Rec.Kit.fw 64 (.var 27), Whir.Rec.Kit.fw 72 (.var 28), Whir.Rec.Kit.fw 80 (.var 29), Whir.Rec.Kit.fw 88 (.var 30), Whir.Rec.Kit.fw 32 (.var 31), Whir.Rec.Kit.fw 40 (.var 32), Whir.Rec.Kit.fw 16 (.var 33)]) (ret := 2243) (al := [(.bin .add .W64 (.var 26) (mul88 (.var 20)), 2, 0)]) (os := [32]) (vs := [gotAddr "free", off fb.1 (88 * fs.length), BitVec.ofNat 64 fs.length, BitVec.ofNat 64 b.terms.size, q.1, BitVec.ofNat 64 (limbW b.constPart 2), 0, dv.1, fb.1, BitVec.ofNat 64 b.side, BitVec.ofNat 64 b.offset, BitVec.ofNat 64 b.kappa, BitVec.ofNat 64 b.rows, BitVec.ofNat 64 (limbW b.constPart 0), BitVec.ofNat 64 (limbW b.constPart 1), BitVec.ofNat 64 dv.2])
    hE C.placed (by omega) hb hpc rfl (fun r hr' ↦ by obtain rfl := List.mem_singleton.mp hr'; exact ⟨Nat.zero_lt_succ 87, _, hfm, 88 * fs.length, rfl, show 88 * fs.length + 88 ≤ 88 * fb.2 by omega⟩) (List.pairwise_singleton _ _)
    ⟨rv e12, rv e15, rv e14, rv hl.l2, rv ebp, rv ebx, trivial⟩ ⟨⟨rfl, by decide, Nat.zero_le _, wv z1⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hl.side.1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hl.offset.1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hl.kappa.1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hl.rows.1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hl.l0)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hl.l1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hcap)⟩, trivial⟩
    (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      exact (mul88_eval var_eval var_eval).trans (BitVec.add_zero _).symm) (by decide)
  -- The pushed block, from a leaf that wrote it.
  have push : ∀ {lf : Leaf} {st1 : MachineState}, lf.Holds (fmB.envAt k (pG c.m0 [gotAddr "free", off fb.1 (88 * fs.length), BitVec.ofNat 64 fs.length, BitVec.ofNat 64 b.terms.size, q.1, BitVec.ofNat 64 (limbW b.constPart 2), 0, dv.1, fb.1, BitVec.ofNat 64 b.side, BitVec.ofNat 64 b.offset, BitVec.ofNat 64 b.kappa, BitVec.ofNat 64 b.rows, BitVec.ofNat 64 (limbW b.constPart 0), BitVec.ofNat 64 (limbW b.constPart 1), BitVec.ofNat 64 dv.2]) st.data) k st1 →
      frIs fmB 2096 (add1 (.var 20)) lf = true → hasByte 2 80 (.un .trunc .W8 (.var 24)) lf = true →
      (hasWord fmB lf.S 2 0 (.var 21) && (hasWord fmB lf.S 2 8 (.var 22) && (hasWord fmB lf.S 2 16 (.var 21) && (hasWord fmB lf.S 2 24 (.var 27) && (hasWord fmB lf.S 2 32 (.var 28) && (hasWord fmB lf.S 2 40 (.var 29) && (hasWord fmB lf.S 2 48 (.var 30) && (hasWord fmB lf.S 2 56 (.var 31) && (hasWord fmB lf.S 2 64 (.var 32) && hasWord fmB lf.S 2 72 (.var 23)))))))))) = true →
      TermsIn st1.data.dmem q.1 b.terms → FW c st1.data 2096 (fs.length + 1) ∧ LeafBlockAt st1.data.dmem (off fb.1 (88 * fs.length)) q.1 b ∧ UsizeAt st1.data.dmem (off fb.1 (88 * fs.length)) q.2 := by
    intro lf st1 hll f1 y1 ws ht
    have f1 := W.word hll f1 (by decide) (Nat.zero_le _)
    rw [add1_nat var_eval] at f1
    have y1 := W.byte hll y1 (by decide) (by rw [W.regions]; exact (by decide : 80 < 88))
    exact ⟨uwF f1 (by omega), slot_block (q := q) (b := b) (r := 2) (x := off fb.1 (88 * fs.length)) W hll (fun _ ↦ rfl) ⟨by decide, Nat.le_refl 2⟩ ws (by rw [hsz]; exact var_eval) var_eval var_eval var_eval var_eval var_eval var_eval var_eval var_eval var_eval (by omega) hl.le hl.ok hl.side.2 hl.offset.2 hl.kappa.2 hl.rows.2
      (by
        rw [ho]
        refine Eq.trans y1 ?_
        ev
        rfl) ht⟩
  refine W.go fmB_walk hs fun lf st1 hlf hll hs1 ↦ ?_
  simp only [fmBLf, wordsIn, frsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨f1, y1⟩, ws⟩, ⟨⟨l0, l1⟩, l2⟩ | ⟨⟨l1, l2⟩, l3⟩⟩ := hlf
  · have h0 := eq_true (has_eval l2 hll.2.1)
    ev at h0
    have h0 := congrArg BitVec.toNat h0
    rw [nat64 (by omega)] at h0
    have h0 : dv.2 = 0 := h0
    have ev0 : vb 48 dv = [] := ite_eq_left h0
    have ev1 : vb 48 q ++ vb 48 dv = vb 48 q ++ [] := by rw [ev0]
    obtain ⟨b1, t1, o1, -⟩ := W.wrote (p := fb.1) (N := 88 * fb.2) (x := off fb.1 (88 * fs.length)) (n := 88) (j := 1) hll l1 (by decide) rfl hfm (by decide) rfl (by omega)
    have t2 := t1 _ hne
    obtain ⟨y2, hB, hU⟩ := push hll f1 y1 (by simp only [Bool.and_eq_true]; exact ws) (hl.terms.move (Eqs.moved (t2.held (held_vb (b := q) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))) hl.le))))
    rw [ev1] at b1 t1
    exact cont _ st1 ⟨fil_push h.fil hr b1 t1 o1 (by decide) (by decide) (by decide) (by decide) y2 hB hU hl.le, t2.fw h.pair (by decide) (by decide), t2.fw h.left (by decide) (by decide)⟩ (at_pc hll (beq_iff_eq.mp l0)) hs1
  · have h0 := eq_false (has_eval l2 hll.2.1)
    ev at h0
    have h0 : dv.2 ≠ 0 := fun e ↦ h0 (by rw [e])
    obtain ⟨p1, p2, b1, t1, o1, -⟩ := W.callsWrote (p := fb.1) (N := 88 * fb.2) (x := off fb.1 (88 * fs.length)) (n := 88) (j := 1) hll l1 (by decide) rfl hfm (by decide) rfl (by omega)
    have t2 := t1 _ hne
    obtain ⟨y2, hB, hU⟩ := push hll f1 y1 (by simp only [Bool.and_eq_true]; exact ws) (hl.terms.move (Eqs.moved (t2.held (held_vb (b := q) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))) hl.le))))
    have evb : vb 48 q ++ vb 48 dv ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) = vb 48 q ++ (dv.1, 48 * dv.2) :: (lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) := by
      rw [vb_pos h0]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [evb] at b1
    refine b1.free (b := (dv.1, 48 * dv.2)) hL.free hE (by omega) p1 ((regIs_eval hll l3).trans var_eval) hs1 fun σ2 st2 p3 b2 t3 r3 s2 ↦ ?_
    have W3 : Walk k c _ _ _ _ fmC _ _ := walkL (i := 2243) (regs := []) (words := []) (ret := 0) (vs := []) hE C.placed (by omega) b2 (p3.trans p2) trivial trivial
    refine W3.go fmC_walk s2 fun lf3 st3 hlf3 hl3 hs3 ↦ ?_
    simp only [fmCLf, atStill, Bool.and_eq_true] at hlf3
    obtain ⟨b3, t4, -⟩ := W3.still hl3 hlf3.2 (by decide)
    have t34 := t3.more t4 (fun _ h ↦ h) (by decide)
    have hnd := ProverAsm.Whir.Open.own_nodup b1.call
    have hfm' : (fb.1, 88 * fb.2) ∈ vb 48 q ++ (lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (vb_mem (by omega))))
    have hsub : ∀ b' ∈ vb 48 q ++ (lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)), b' ∈ vb 48 q ++ vb 48 dv ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) := fun b' hb' ↦ by
      rw [evb]
      exact (List.mem_append.mp hb').elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have eb : Eqs st1.data.dmem st3.data.dmem fb.1 (88 * fb.2) := t34.held (.inr ⟨_, List.mem_cons_of_mem _ hfm', rfl, Nat.le_refl _⟩)
    have b3' : Body c σ2 lines (vb 48 q ++ [] ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) 0 st3.data := by rw [List.append_nil, List.append_assoc]; exact b3
    have tk : ∀ keep, (∀ b' ∈ keep, b' ∈ vb 48 q ++ [] ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) ∧ b' ≠ (fb.1, 88 * fb.2)) → Stay c [(0, 0), (2096, 2104)] ((balancePs c.m0, 288) :: keep) st.data st3.data := fun keep hk ↦ by
      have hk' : ∀ b' ∈ keep, b' ∈ vb 48 q ++ (lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) := fun b' hb' ↦ by
        have := (hk b' hb').1
        rwa [List.append_nil, List.append_assoc] at this
      exact (t1 keep fun b' hb' ↦ ⟨hsub b' (hk' b' hb'), (hk b' hb').2⟩).more t34 (fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (hk' x hx)) (by decide)
    have hslot : Moved st1.data.dmem st3.data.dmem (off fb.1 (88 * fs.length)) (off fb.1 (88 * fs.length)) 88 := (Eqs.moved eb).sub (by omega)
    have hB := lb_moved hB hslot ((Eqs.moved (t34.held (held_vb (b := q) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)) hl.le))))
    have t5 := tk (lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1))
    have f104 := t34.fw (t2.fw h.pair (by decide) (by decide)) (by decide) (by decide)
    have f608 := t34.fw (t2.fw h.left (by decide) (by decide)) (by decide) (by decide)
    exact cont _ st3 ⟨fil_push h.fil hr b3' tk (fun i h1 h2 ↦ (eb i h1).trans (o1 i h1 h2)) (by decide) (by decide) (by decide) (by decide) (t34.fw y2 (by decide) (by decide)) hB ((hslot.head (by decide)).usize hU) hl.le, f104, f608⟩ (at_pc hl3 (beq_iff_eq.mp hlf3.1)) hs3

/-- **The clone of block `j + 1` is pushed** to `filled`, and the delta freed (2216 to 1985), or a refused allocation. -/
theorem clone_push (C : GrpCtx k Sr c bs buf own1 d1 s0) (S : Src bs buf T own1 d1) (hL : FilLib c Sr) (h : Cln c bs buf own1 lines d1 js ps fb ft j q dv st.data) (hj : j + 1 < js.length) (ebp : reg st.data .rbp = blkPtr buf js (j + 1)) (hpc : st.pc = Host.addrOf (k + 2216)) (hs : Reaches s0 st)
    (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ fb ft st', Aft c bs buf own1 lines d1 js ps fb ft ((filledOf (blksOf bs js)).take (j + 1) ++ [sBlk bs js (j + 1)]) j [] st'.data → st'.pc = Host.addrOf (k + 1985) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨fs, efs⟩ : ∃ fs, fs = (filledOf (blksOf bs js)).take (j + 1) := ⟨_, rfl⟩
  have hA' := h.aft
  rw [← efs] at cont hA'
  have hl := h.loose
  obtain ⟨z0, z1, z2, z3, z4⟩ := hA'.fil.hdr
  obtain ⟨σ1, hb⟩ := hA'.fil.held.body
  have hA := hA'.fil.held.src S C hj
  rw [show (blksOf bs js).getD (j + 1) default = sBlk bs js (j + 1) from rfl] at hA
  have up : ∀ y ∈ own1, y ∈ vb 48 q ++ vb 48 dv ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) := fun y hy ↦ List.mem_append_right _ (List.mem_append_right _ hy)
  have W : Walk k c _ _ _ _ fmA _ _ := walkR (i := 2216) (rsN := [(18, 88)]) (regs := [(.rbp, .ptr 1 0)]) (words := [Whir.Rec.Kit.fw 2096 (.var 19), Whir.Rec.Kit.fw 2080 (.var 20)]) (ret := 2224) (al := []) (os := []) (vs := [blkPtr buf js (j + 1), BitVec.ofNat 64 fs.length, BitVec.ofNat 64 fb.2]) hE C.placed (by omega) hb hpc (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact (hA.mono up).part) (List.pairwise_singleton _ _)
    ⟨ebp.trans (BitVec.add_zero _).symm, trivial⟩ ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn z2)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn z0)⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W.go fmA_walk hs fun lf st1 hlf hll hs1 ↦ ?_
  simp only [fmALf, regsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at hlf
  obtain ⟨⟨x1, x2⟩, hlf⟩ := hlf
  have x1 := (regIs_eval hll x1).trans (onto_zero (b := sBlk bs js (j + 1)) (p := (T (js.getD (j + 1) 0)).1) (by rw [W.base (i := 0)]; exact hA.at_) hA.onto)
  have x2 := (regIs_eval hll x2).trans var_eval
  have hq : ∀ x ∈ vb 48 q, x ∈ (balancePs c.m0, 288) :: (vb 48 q ++ vb 48 dv ++ (vb 8 ps ++ own1)) := fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))
  have hq' : ∀ x ∈ vb 48 q, x ∈ (balancePs c.m0, 288) :: (vb 48 q ++ vb 48 dv ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) := fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
  rcases hlf with ⟨⟨l0, l1⟩, l2⟩ | ⟨⟨l1, l2⟩, l3⟩
  · have hn := ne_true (has_eval l2 hll.2.1)
    ev at hn
    obtain ⟨b1, t1, r1⟩ := W.still hll l1 (by decide)
    exact clone_store C hL (hA'.keep b1 ⟨t1.fr, t1.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide) (by decide)) (Nat.lt_of_le_of_ne z3 fun e ↦ hn (by rw [e])) (hl.keep t1 hq' (by decide) (by decide) (r1 _ (by simp))) hA.onto h.size (t1.fw h.cap (by decide) (by decide)) ((r1 _ (by simp)).trans h.r15) ((r1 _ (by simp)).trans h.r14) ((r1 _ (by simp)).trans h.rbx) x2 x1
      (at_pc hll (beq_iff_eq.mp l0)) hs1 (cont fb)
  · have hn := ne_false (has_eval l2 hll.2.1)
    ev at hn
    have hn := congrArg BitVec.toNat hn
    rw [nat64 (by omega), nat64 (by omega)] at hn
    obtain ⟨p1, p2, b1, t1, r1⟩ := W.calls hll l1 (by decide)
    refine fil_grow C hL hA'.fil hn ⟨t1.fr.mono (by decide), t1.own⟩ b1 p1 ((regIs_eval hll l3).trans (W.frP _)) (t1.fw z0 (by decide) (by decide)) (t1.fw z1 (by decide) (by decide)) (t1.fw z2 (by decide) (by decide)) hs1 hR fun fb' st2 p3 hF hr t2 r2 s2 ↦ ?_
    have rr : ∀ r ∈ [Reg64.r13, .r14, .r15, .rbx], reg st2.data r = reg st.data r := fun r hr ↦ (r2 r (by revert hr; cases r <;> simp [calleeSaved])).trans (r1 r hr)
    exact clone_store C hL ⟨hF, t2.fw (t1.fw hA'.pair (by decide) (by decide)) (by decide) (by decide), t2.fw (t1.fw hA'.left (by decide) (by decide)) (by decide) (by decide)⟩ hr ((hl.keep t1 hq' (by decide) (by decide) (r1 _ (by simp))).keep t2 hq (by decide) (by decide) (r2 _ rfl)) hA.onto h.size
      (t2.fw (t1.fw h.cap (by decide) (by decide)) (by decide) (by decide)) ((rr _ (by simp)).trans h.r15) ((rr _ (by simp)).trans h.r14) ((rr _ (by simp)).trans h.rbx) ((r2 _ rfl).trans x2) ((r2 _ rfl).trans x1) (p3.trans p2) s2 (cont fb')

/-- **The clone of block `j + 1`** (2187 to 2216), or a refused allocation. -/
theorem clone_made (C : GrpCtx k Sr c bs buf own1 d1 s0) (S : Src bs buf T own1 d1) (hL : FilLib c Sr) (h : Aft c bs buf own1 lines d1 js ps fb ft ((filledOf (blksOf bs js)).take (j + 1)) j (vb 48 dv) st.data) (hj : j + 1 < js.length) (ebp : reg st.data .rbp = blkPtr buf js (j + 1))
    (e15 : reg st.data .r15 = BitVec.ofNat 64 (sBlk bs js (j + 1)).terms.size) (e12 : reg st.data .r12 = BitVec.ofNat 64 dv.2) (ebx : reg st.data .rbx = dv.1) (hpc : st.pc = Host.addrOf (k + 2187)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ q st', Cln c bs buf own1 lines d1 js ps fb ft j q dv st'.data → reg st'.data .rbp = blkPtr buf js (j + 1) → st'.pc = Host.addrOf (k + 2216) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hb⟩ := h.fil.held.body
  have hA := h.fil.held.src S C hj
  rw [show (blksOf bs js).getD (j + 1) default = sBlk bs js (j + 1) from rfl] at hA
  obtain ⟨b, eb⟩ : ∃ b, b = sBlk bs js (j + 1) := ⟨_, rfl⟩
  obtain ⟨tb, etb⟩ : ∃ tb, tb = T (js.getD (j + 1) 0) := ⟨_, rfl⟩
  obtain ⟨fs, efs⟩ : ∃ fs, fs = (filledOf (blksOf bs js)).take (j + 1) := ⟨_, rfl⟩
  rw [← eb] at e15
  rw [← eb, ← etb] at hA
  rw [← efs] at hb h
  have fin : ∀ q st', Aft c bs buf own1 lines d1 js ps fb ft fs j (vb 48 q ++ vb 48 dv) st'.data → Loose c b q 32 40 .r13 st'.data → q.2 = b.terms.size → FW c st'.data 16 dv.2 → reg st'.data .r15 = BitVec.ofNat 64 b.terms.size → reg st'.data .r14 = q.1 → reg st'.data .rbx = dv.1 → reg st'.data .rbp = blkPtr buf js (j + 1) →
      st'.pc = Host.addrOf (k + 2216) → Reaches s0 st' → Eventually (step1 Host.exe) R st' := fun q st' h1 h2 h3 h4 h5 h6 h7 h8 ↦ cont q st' ⟨efs ▸ h1, eb ▸ h2, eb ▸ h3, h4, eb ▸ h5, h6, h7⟩ h8
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := lb_words hA.at_
  have hbd := lb_bounds hA.at_
  have up : ∀ y ∈ own1, y ∈ vb 48 dv ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) := fun y hy ↦ List.mem_append_right _ (List.mem_append_right _ hy)
  have hdv : dv.2 < 2 ^ 64 := by
    by_cases h0 : dv.2 = 0
    · rw [h0]; decide
    · have := (ProverAsm.Whir.Open.own_live hb.call (List.mem_append_left _ (List.mem_append_left _ (vb_mem (k := 48) h0)))).2.2.2.1
      simp only at this
      omega
  have W : Walk k c _ _ _ _ flX _ _ := walkR (i := 2187) (rsN := [(18, 88)]) (regs := [(.rbp, .ptr 1 0), (.r15, .var 19), (.r12, .var 20)]) (words := [⟨1, 8, 8, .var 21⟩, ⟨1, 24, 8, .var 22⟩, ⟨1, 32, 8, .var 23⟩, ⟨1, 40, 8, .var 24⟩, ⟨1, 48, 8, .var 25⟩, ⟨1, 56, 8, .var 26⟩, ⟨1, 64, 8, .var 27⟩, ⟨1, 72, 8, .var 28⟩]) (ret := 2205) (al := []) (os := [32]) (vs := [blkPtr buf js (j + 1), BitVec.ofNat 64 b.terms.size, BitVec.ofNat 64 dv.2, tb.1, BitVec.ofNat 64 b.side, BitVec.ofNat 64 b.offset, BitVec.ofNat 64 b.kappa, BitVec.ofNat 64 b.rows, BitVec.ofNat 64 (limbW b.constPart 0), BitVec.ofNat 64 (limbW b.constPart 1), BitVec.ofNat 64 (limbW b.constPart 2)])
    hE C.placed (by omega) hb hpc (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact (hA.mono up).part) (List.pairwise_singleton _ _) ⟨ebp.trans (BitVec.add_zero _).symm, rv e15, rv e12, trivial⟩
    ⟨⟨rfl, by decide, (by decide : 1 ≤ 1), wv v1⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv v3⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv v4⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv v5⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv v6⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv v7⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv v8⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv v9⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (by decide)
  have en : (Sym.var 19).eval (flX.envAt k (pG c.m0 [blkPtr buf js (j + 1), BitVec.ofNat 64 b.terms.size, BitVec.ofNat 64 dv.2, tb.1, BitVec.ofNat 64 b.side, BitVec.ofNat 64 b.offset, BitVec.ofNat 64 b.kappa, BitVec.ofNat 64 b.rows, BitVec.ofNat 64 (limbW b.constPart 0), BitVec.ofNat 64 (limbW b.constPart 1), BitVec.ofNat 64 (limbW b.constPart 2)]) st.data) = BitVec.ofNat 64 b.terms.size := var_eval
  refine W.go flX_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [flXLf, regsAre, frsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨f1, f2, f3, f4, f5, f6, f7⟩, x1, x2⟩, hlf⟩ := hlf
  have f1 := W.word hl f1 (by decide) (Nat.zero_le _)
  have f2 := W.word hl f2 (by decide) (Nat.zero_le _)
  have f3 := W.word hl f3 (by decide) (Nat.zero_le _)
  have f4 := W.word hl f4 (by decide) (Nat.zero_le _)
  have f5 := W.word hl f5 (by decide) (Nat.zero_le _)
  have f6 := W.word hl f6 (by decide) (Nat.zero_le _)
  have f7 := W.word hl f7 (by decide) (Nat.zero_le _)
  rw [var_eval] at f1 f2 f3 f4 f5 f6 f7
  have f1 : FW c st1.data 16 dv.2 := uwF f1 hdv
  have f2 : FW c st1.data 64 b.side := uwF f2 hbd.2.1
  have f3 : FW c st1.data 72 b.offset := uwF f3 hbd.2.2.1
  have f4 : FW c st1.data 80 b.kappa := uwF f4 hbd.2.2.2.1
  have f5 : FW c st1.data 88 b.rows := uwF f5 hbd.2.2.2.2
  have f6 : FW c st1.data 32 (limbW b.constPart 0) := uwF f6 (limbW_lt _ _)
  have f7 : FW c st1.data 40 (limbW b.constPart 1) := uwF f7 (limbW_lt _ _)
  have x1 := (regIs_eval hl x1).trans (W.ptr0 (i := 0))
  have x2 := (regIs_eval hl x2).trans en
  rcases hlf with ⟨⟨l0, l1, l2⟩, l3, l4⟩ | ⟨⟨⟨l0, l1⟩, y1, y2, y3, y4⟩, g8⟩
  · have hz := of_decide_eq_false (tested_eval l0 hl.2.1)
    rw [en] at hz
    have hz : b.terms.size = 0 := by
      have := congrArg BitVec.toNat (not_not.mp hz)
      rwa [nat64 hbd.1] at this
    obtain ⟨b1, t1, r1⟩ := W.still hl l2 (by decide)
    exact fin (8#64, 0) st1 (h.keep b1 ⟨t1.fr, t1.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide) (by decide)) ⟨fun t ht ↦ absurd ht (by omega), by rw [hz], ⟨by decide, by decide⟩, ⟨f2, hbd.2.1⟩, ⟨f3, hbd.2.2.1⟩, ⟨f4, hbd.2.2.2.1⟩, ⟨f5, hbd.2.2.2.2⟩, f6, f7, (regIs_eval hl l4).trans var_eval⟩ hz.symm f1 x2
      ((regIs_eval hl l3).trans (by simp only [Sym.eval])) ((r1 _ (by simp)).trans ebx) x1 (at_pc hl (beq_iff_eq.mp l1)) hs1
  · have hz := of_decide_eq_true (tested_eval l0 hl.2.1)
    rw [en] at hz
    have hz : 0 < b.terms.size := Nat.pos_of_ne_zero fun e ↦ hz (congrArg (BitVec.ofNat 64) e)
    obtain ⟨p1, p2, b1, t1, r1⟩ := W.calls hl l1 (by decide)
    have g8 := W.word hl g8 (by decide) (Nat.zero_le _)
    rw [var_eval] at g8
    have hle := hA.le
    have htm : (tb.1, 48 * tb.2) ∈ vb 48 dv ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) := up _ (hA.held _ (vb_mem (by omega)))
    have hlt := (ProverAsm.Whir.Open.own_live hb.call htm).2.2.2.1
    simp only at hlt
    refine b1.rustAlloc C.jobs hL.alloc hE (by omega) p1 p2 alloc2204 (n := 48 * b.terms.size) (by rw [regIs_eval hl y1, x48_eval en]; exact nat64 (by omega)) (by rw [regIs_eval hl y2]; rfl) (by omega) hs1 fun σ2 st2 p3 b2 t2 r2 s2 g2 ↦ ?_
    refine alloc_walk (σ2 := σ2) flY_walk (fun own' _ hb' ↦ walkL (i := 2205) (regs := [(.rax, .var 18)]) (words := []) (ret := 4321) (vs := [reg st2.data .rax]) hE C.placed (by omega) hb' p3 ⟨rv rfl, trivial⟩ trivial) rfl b2 g2 s2 hR fun g3 g4 W3 lf3 st3 hlf3 hl3 hs3 ↦ ?_
    simp only [flYq, atStill, Bool.and_eq_true] at hlf3
    obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := hlf3
    obtain ⟨b3, t3, r3⟩ := W3.still hl3 q2 (by decide)
    have q3 := (regIs_eval hl3 q3).trans var_eval
    have q4 := (regIs_eval hl3 q4).trans var_eval
    obtain ⟨y, ey⟩ : ∃ y, y = reg st2.data .rax := ⟨_, rfl⟩
    have q3 : reg st3.data .rax = y := q3.trans ey.symm
    have q4 : reg st3.data .r14 = y := q4.trans ey.symm
    have g3' : y ≠ 0 := by rw [ey]; exact g3
    have g4' : y.toNat % 8 = 0 := by rw [ey]; exact g4
    rw [← ey] at b3 t3
    have r13 : ∀ r ∈ [Reg64.r12, .r13, .r15, .rbp, .rbx], reg st3.data r = reg st1.data r := fun r hr ↦ (r3 r hr).trans (r2 r (by revert r; decide))
    have t13 : Stay c [(0, 0), (8, 24), (32, 48), (64, 96)] ((balancePs c.m0, 288) :: (vb 48 dv ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1))) st.data st3.data :=
      ((⟨t1.fr.mono (by decide), t1.own⟩ : Stay c [(0, 0), (8, 24), (32, 48), (64, 96)] _ _ _).more t2 (fun _ h ↦ h) (by decide)).more t3 (sub_cons [_] _) (by decide)
    have hsrc : TermsIn st3.data.dmem tb.1 b.terms := TermsIn.move hA.at_.1.2 (Eqs.moved (t13.held (.inr ⟨_, List.mem_cons_of_mem _ htm, rfl, by simp only; omega⟩)))
    refine copy_terms C hL flG_walk3 (by decide) b3 (p := tb.1) (N := tb.2) htm hle hz q3 ((r13 _ (by simp)).trans ((regIs_eval hl y3).trans var_eval)) ((r13 _ (by simp)).trans ((regIs_eval hl y4).trans (x48_eval en))) hsrc (at_pc hl3 (beq_iff_eq.mp q1)) hs3 fun st4 p4 b4 t4 r4 ht4 s4 ↦ ?_
    have fr4 : ∀ {o v : Nat}, FW c st1.data o v → o + 8 ≤ 2528 → FW c st4.data o v := fun hw ho ↦ t4.fw (t3.fw (t2.fw hw rfl ho) rfl ho) rfl ho
    have W5 : Walk k c _ _ _ _ flZ _ _ := walkL (i := 2212) (regs := []) (words := [Whir.Rec.Kit.fw 8 (.var 18)]) (ret := 0) (vs := [BitVec.ofNat 64 (limbW b.constPart 2)]) hE C.placed (by omega) b4 p4 trivial ⟨⟨rfl, by decide, Nat.zero_le _, wv (fr4 g8 (by decide))⟩, trivial⟩
    refine W5.go flZ_walk s4 fun lf5 st5 hlf5 hl5 hs5 ↦ ?_
    simp only [flZLf, atStill, Bool.and_eq_true] at hlf5
    obtain ⟨⟨u1, u2⟩, u3⟩ := hlf5
    obtain ⟨b5, t5, r5⟩ := W5.still hl5 u2 (by decide)
    have t := (t13.more t4 (fun _ h ↦ h) (by decide)).more t5 (sub_cons [_] _) (by decide)
    have evb : vb 48 (y, b.terms.size) = [(y, 48 * b.terms.size)] := vb_pos (by simp only; omega)
    have b5' : Body c σ2 lines (vb 48 (y, b.terms.size) ++ vb 48 dv ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) 0 st5.data := by rw [evb]; exact b5
    have fr5 : ∀ {o v : Nat}, FW c st1.data o v → o + 8 ≤ 2528 → FW c st5.data o v := fun hw ho ↦ t5.fw (fr4 hw ho) rfl ho
    have r45 : ∀ r ∈ [Reg64.r14, .r15, .rbp, .rbx], reg st5.data r = reg st3.data r := fun r hr ↦ (r5 r hr).trans (r4 r hr)
    exact fin (y, b.terms.size) st5 (h.keep b5' ⟨t.fr, t.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide) (by decide))
      ⟨ht4.move (Eqs.moved (t5.held (.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, Nat.le_refl _⟩))), Nat.le_refl _, ⟨g3', g4'⟩, ⟨fr5 f2 (by decide), hbd.2.1⟩, ⟨fr5 f3 (by decide), hbd.2.2.1⟩, ⟨fr5 f4 (by decide), hbd.2.2.2.1⟩, ⟨fr5 f5 (by decide), hbd.2.2.2.2⟩, fr5 f6 (by decide), fr5 f7 (by decide), (regIs_eval hl5 u3).trans var_eval⟩
      rfl (fr5 f1 (by decide)) ((r45 _ (by simp)).trans ((r13 _ (by simp)).trans x2)) ((r45 _ (by simp)).trans q4) ((r45 _ (by simp)).trans ((r13 _ (by simp)).trans ((r1 _ (by simp)).trans ebx))) ((r45 _ (by simp)).trans ((r13 _ (by simp)).trans x1)) (at_pc hl5 (beq_iff_eq.mp u1)) hs5

/-- **The end of window `j`** (2164 to 1985): the model's block of the window is pushed to `filled`, or an allocation is refused. -/
theorem win_end (C : GrpCtx k Sr c bs buf own1 d1 s0) (S : Src bs buf T own1 d1) (hL : FilLib c Sr) (h : DlEnd c bs buf own1 lines d1 js ps fb ft j dv (dts (blksOf bs js) j (sBlk bs js (j + 1)).terms.size) st.data) (hpc : st.pc = Host.addrOf (k + 2164)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ fb ft st', Aft c bs buf own1 lines d1 js ps fb ft ((filledOf (blksOf bs js)).take (j + 2)) j [] st'.data → st'.pc = Host.addrOf (k + 1985) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hj := h.win.range
  have hL1 : j + 1 < (blksOf bs js).length := by rw [blksOf_length]; exact hj
  rw [filledOf_take_succ hL1] at cont
  obtain ⟨d, ed⟩ : ∃ d, d = deltaOf (blksOf bs js) j := ⟨_, rfl⟩
  have edt : dts (blksOf bs js) j (sBlk bs js (j + 1)).terms.size = d.terms := by rw [ed]; exact dts_all _ _
  rw [edt] at h
  obtain ⟨σ1, hb⟩ := h.win.fil.held.body
  have hlen := h.win.fil.held.len
  have hA := h.win.fil.held.src S C hj
  have hB := h.win.fil.held.src S C (i := j) (by omega)
  rw [show (blksOf bs js).getD (j + 1) default = sBlk bs js (j + 1) from rfl] at hA
  rw [show (blksOf bs js).getD j default = sBlk bs js j from rfl] at hB
  have hnx : nextOf (blksOf bs js) j = if d.terms.size < (sBlk bs js (j + 1)).terms.size then d else sBlk bs js (j + 1) := by rw [ed]; rfl
  rw [hnx] at cont
  have d1' : d.side = (sBlk bs js (j + 1)).side ∧ d.offset = (sBlk bs js (j + 1)).offset ∧ d.kappa = (sBlk bs js (j + 1)).kappa ∧ d.rows = (sBlk bs js (j + 1)).rows ∧ d.onto = true ∧ d.constPart = (sBlk bs js j).constPart + (sBlk bs js (j + 1)).constPart := by rw [ed]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨b1, eb1⟩ : ∃ b1, b1 = sBlk bs js (j + 1) := ⟨_, rfl⟩
  obtain ⟨b0, eb0⟩ : ∃ b0, b0 = sBlk bs js j := ⟨_, rfl⟩
  obtain ⟨fs, efs⟩ : ∃ fs, fs = (filledOf (blksOf bs js)).take (j + 1) := ⟨_, rfl⟩
  have hfl : fs.length = j + 1 := by rw [efs, List.length_take, filledOf_length, blksOf_length]; omega
  have hW := h.win
  have hF := hW.fil
  rw [← efs] at cont hF hb
  rw [← eb1] at hA d1' cont
  rw [← eb0] at hB d1'
  obtain ⟨z0, z1, z2, z3, z4⟩ := hF.hdr
  rw [hfl] at z2
  obtain ⟨-, v2, v3, v4, v5, v6, v7, v8, v9⟩ := lb_words hA.at_
  obtain ⟨-, -, -, -, -, -, u7, u8, u9⟩ := lb_words hB.at_
  have hbd := lb_bounds hA.at_
  have p1 := ptrs_get hF.held.ptrs hj
  have up : ∀ y ∈ own1, y ∈ vb 48 dv ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) := fun y hy ↦ List.mem_append_right _ (List.mem_append_right _ hy)
  have hpm : (ps.1, 8 * ps.2) ∈ vb 48 dv ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) := List.mem_append_right _ hF.held.fits
  have hpn : ∀ y ∈ own1, y ≠ (ps.1, 8 * ps.2) := fun y hy e ↦ by
    have hnd := (List.nodup_append.mp (ProverAsm.Whir.Open.own_nodup hb.call)).2.1
    rw [vb_pos (by omega)] at hnd
    exact (List.nodup_cons.mp hnd).1 (e ▸ hy)
  have hap : ∀ {a : BitVec 64}, PartOf own1 (a, 88) → Apart (off ps.1 (8 * (j + 1))) 8 a 88 := fun hp ↦ (hp.apart hb (fun y hy ↦ ⟨up y hy, hpn y hy⟩) hpm (o := 8 * (j + 1)) (n := 8) (by decide) (by simp only; omega)).symm
  have hbb : Apart (blkPtr buf js (j + 1)) 88 (blkPtr buf js j) 88 := by
    have hsz := C.size
    have r1 := hF.held.range _ (getD_mem hj)
    have r0 := hF.held.range _ (getD_mem (i := j) (by omega : j < js.length))
    refine slots_apart (N := 88 * buf.2) (ProverAsm.Whir.Open.own_live hb.call (up _ C.mem)).2.1 (fun e ↦ ?_) (by omega) (by omega) (by decide)
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega : j < js.length)] at e
    exact absurd ((List.Nodup.getElem_inj_iff hF.held.nodup).mp e) (by omega)
  have hdt : d.terms.size < 2 ^ 57 := by
    by_cases h0 : dv.2 = 0
    · have := h.le; omega
    · have := (ProverAsm.Whir.Open.own_live hb.call (List.mem_append_left _ (List.mem_append_left _ (vb_mem (k := 48) h0)))).2.2.2.1
      have := h.le
      simp only at *
      omega
  have W : Walk k c _ _ _ _ flU _ _ := walkR (i := 2164) (rsN := [(18, 8), (19, 88), (20, 88)]) (regs := [(.rdx, .ptr 2 0), (.r13, .var 21)]) (words := [Whir.Rec.Kit.fw 104 (.var 22), ⟨1, 0, 8, .ptr 2 0⟩, Whir.Rec.Kit.fw 232 (.ptr 3 0), ⟨2, 16, 8, .var 23⟩, ⟨2, 24, 8, .var 24⟩, ⟨2, 32, 8, .var 25⟩, ⟨2, 40, 8, .var 26⟩, ⟨2, 48, 8, .var 27⟩, ⟨2, 56, 8, .var 28⟩, ⟨2, 64, 8, .var 29⟩, ⟨2, 72, 8, .var 30⟩, ⟨3, 56, 8, .var 31⟩, ⟨3, 64, 8, .var 32⟩, ⟨3, 72, 8, .var 33⟩, Whir.Rec.Kit.fw 2096 (.var 34), Whir.Rec.Kit.fw 2080 (.var 35)]) (ret := 2186) (al := [(.bin .add .W64 (.lit 8) (.var 22), 1, 0)]) (os := [16]) (vs := [off ps.1 (8 * (j + 1)), blkPtr buf js (j + 1), blkPtr buf js j, BitVec.ofNat 64 d.terms.size, off ps.1 (8 * j), BitVec.ofNat 64 b1.terms.size, BitVec.ofNat 64 b1.side, BitVec.ofNat 64 b1.offset, BitVec.ofNat 64 b1.kappa, BitVec.ofNat 64 b1.rows, BitVec.ofNat 64 (limbW b1.constPart 0), BitVec.ofNat 64 (limbW b1.constPart 1),
      BitVec.ofNat 64 (limbW b1.constPart 2), BitVec.ofNat 64 (limbW b0.constPart 0), BitVec.ofNat 64 (limbW b0.constPart 1), BitVec.ofNat 64 (limbW b0.constPart 2), BitVec.ofNat 64 (j + 1), BitVec.ofNat 64 fb.2]) hE C.placed (by omega) hb hpc
    (fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨Nat.zero_lt_succ 7, _, hpm, 8 * (j + 1), rfl, show 8 * (j + 1) + 8 ≤ 8 * ps.2 by omega⟩
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact (hA.mono up).part
        · obtain rfl := List.mem_singleton.mp hr
          exact (hB.mono up).part)
    (List.pairwise_cons.mpr ⟨fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hap hA.part
      · obtain rfl := List.mem_singleton.mp hr
        exact hap hB.part, List.pairwise_cons.mpr ⟨fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact hbb, List.pairwise_singleton _ _⟩⟩)
    ⟨h.rdx.trans (BitVec.add_zero _).symm, rv h.r13, trivial⟩
    ⟨⟨rfl, by decide, Nat.zero_le _, wv hW.pair⟩, ⟨rfl, by decide, (by decide : 1 ≤ 3), pw (by rw [show adr c _ 1 0 = off ps.1 (8 * (j + 1)) from off_zero _]; exact p1) (BitVec.add_zero _)⟩, ⟨rfl, by decide, Nat.zero_le _, pw h.b0 (BitVec.add_zero _)⟩, ⟨rfl, by decide, (by decide : 2 ≤ 3), wv v2⟩, ⟨rfl, by decide, (by decide : 2 ≤ 3), wv v3⟩, ⟨rfl, by decide, (by decide : 2 ≤ 3), wv v4⟩, ⟨rfl, by decide, (by decide : 2 ≤ 3), wv v5⟩, ⟨rfl, by decide, (by decide : 2 ≤ 3), wv v6⟩, ⟨rfl, by decide, (by decide : 2 ≤ 3), wv v7⟩, ⟨rfl, by decide, (by decide : 2 ≤ 3), wv v8⟩, ⟨rfl, by decide, (by decide : 2 ≤ 3), wv v9⟩, ⟨rfl, by decide, (by decide : 3 ≤ 3), wv u7⟩, ⟨rfl, by decide, (by decide : 3 ≤ 3), wv u8⟩, ⟨rfl, by decide, (by decide : 3 ≤ 3), wv u9⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn z2)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn z0)⟩, trivial⟩
    (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      ev
      refine (BitVec.add_comm _ _).trans ((off_add ps.1 (8 * j) 8).trans ?_)
      exact (BitVec.add_zero _).symm) (by decide)
  obtain ⟨g, eg⟩ : ∃ g, g = pG c.m0 [off ps.1 (8 * (j + 1)), blkPtr buf js (j + 1), blkPtr buf js j, BitVec.ofNat 64 d.terms.size, off ps.1 (8 * j), BitVec.ofNat 64 b1.terms.size, BitVec.ofNat 64 b1.side, BitVec.ofNat 64 b1.offset, BitVec.ofNat 64 b1.kappa, BitVec.ofNat 64 b1.rows, BitVec.ofNat 64 (limbW b1.constPart 0), BitVec.ofNat 64 (limbW b1.constPart 1),
      BitVec.ofNat 64 (limbW b1.constPart 2), BitVec.ofNat 64 (limbW b0.constPart 0), BitVec.ofNat 64 (limbW b0.constPart 1), BitVec.ofNat 64 (limbW b0.constPart 2), BitVec.ofNat 64 (j + 1), BitVec.ofNat 64 fb.2] := ⟨_, rfl⟩
  rw [← eg] at W
  have vv : ∀ {i : Nat} {x : BitVec 64}, g i = x → (Sym.var i).eval (flU.envAt k g st.data) = x := fun h ↦ var_eval.trans h
  have e21 := vv (i := 21) (x := BitVec.ofNat 64 d.terms.size) (by rw [eg]; rfl)
  have e23 := vv (i := 23) (x := BitVec.ofNat 64 b1.terms.size) (by rw [eg]; rfl)
  have e34 := vv (i := 34) (x := BitVec.ofNat 64 (j + 1)) (by rw [eg]; rfl)
  have e35 := vv (i := 35) (x := BitVec.ofNat 64 fb.2) (by rw [eg]; rfl)
  have e22 : (Sym.bin .add .W64 (.lit 8) (.var 22)).eval (flU.envAt k g st.data) = off ps.1 (8 * (j + 1)) := by
    have := vv (i := 22) (x := off ps.1 (8 * j)) (by rw [eg]; rfl)
    simp only [Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq] at this ⊢
    rw [this]
    exact (BitVec.add_comm _ _).trans (off_add ps.1 (8 * j) 8)
  have hx : ∀ {i' : Nat} {a a' : Nat}, g a = BitVec.ofNat 64 (limbW b1.constPart i') → g a' = BitVec.ofNat 64 (limbW b0.constPart i') → (xorS (.var a) (.var a')).eval (flU.envAt k g st.data) = BitVec.ofNat 64 (limbW d.constPart i') := fun h1 h2 ↦
    (xorS_eval (vv h1) (vv h2)).trans (by rw [d1'.2.2.2.2.2, limbW_add, Nat.xor_comm])
  refine W.go flU_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [flULf, regsAre, frsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ⟨⟨⟨⟨l0, l1⟩, l2⟩, x1, x2⟩, f1⟩ | ⟨⟨⟨l2, x1, x2, x3⟩, f1, f2, f3, f4, f5, f6, f7⟩, hlf⟩
  · have hn := ge_true (has_eval l2 hl.2.1)
    rw [e21, e23, nat64 (by omega), nat64 hbd.1] at hn
    rw [ite_eq_right hn, eb1] at cont
    obtain ⟨b2, t2, r2⟩ := W.still hl l1 (by decide)
    have f1 := W.word hl f1 (by decide) (Nat.zero_le _)
    rw [e22] at f1
    have hF2 := hF.keep b2 ⟨t2.fr, t2.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide)
    rw [efs] at hF2 cont
    exact clone_made C S hL ⟨hF2, f1, t2.fw hW.left (by decide) (by decide)⟩ hj ((regIs_eval hl x1).trans ((W.ptr0 (i := 1)).trans rfl)) (by rw [← eb1]; exact (regIs_eval hl x2).trans e23) ((r2 _ (by simp)).trans h.r12) ((r2 _ (by simp)).trans h.rbx) (at_pc hl (beq_iff_eq.mp l0)) hs1 hR
      fun q st' K e p s ↦ clone_push C S hL K hj e p s hR cont
  · have hn := ge_false (has_eval l2 hl.2.1)
    rw [e21, e23, nat64 (by omega), nat64 hbd.1] at hn
    rw [ite_eq_left hn] at cont
    have f1 := W.word hl f1 (by decide) (Nat.zero_le _)
    have f2 := W.word hl f2 (by decide) (Nat.zero_le _)
    have f3 := W.word hl f3 (by decide) (Nat.zero_le _)
    have f4 := W.word hl f4 (by decide) (Nat.zero_le _)
    have f5 := W.word hl f5 (by decide) (Nat.zero_le _)
    have f6 := W.word hl f6 (by decide) (Nat.zero_le _)
    have f7 := W.word hl f7 (by decide) (Nat.zero_le _)
    rw [e22] at f1
    rw [vv (x := BitVec.ofNat 64 d.side) (by rw [eg, d1'.1]; rfl)] at f2
    rw [vv (x := BitVec.ofNat 64 d.offset) (by rw [eg, d1'.2.1]; rfl)] at f3
    rw [vv (x := BitVec.ofNat 64 d.kappa) (by rw [eg, d1'.2.2.1]; rfl)] at f4
    rw [vv (x := BitVec.ofNat 64 d.rows) (by rw [eg, d1'.2.2.2.1]; rfl)] at f5
    rw [hx (i' := 0) (by rw [eg]; rfl) (by rw [eg]; rfl)] at f6
    rw [hx (i' := 1) (by rw [eg]; rfl) (by rw [eg]; rfl)] at f7
    have x1 := (regIs_eval hl x1).trans e21
    have x2 := (regIs_eval hl x2).trans (hx (i' := 2) (by rw [eg]; rfl) (by rw [eg]; rfl))
    have x3 := (regIs_eval hl x3).trans e34
    have L1 : TermsIn st1.data.dmem dv.1 d.terms → Loose c d dv 16 24 .r14 st1.data := fun ht ↦ ⟨ht, h.le, h.ok, ⟨uwF f2 (by rw [d1'.1]; exact hbd.2.1), by rw [d1'.1]; exact hbd.2.1⟩, ⟨uwF f3 (by rw [d1'.2.1]; exact hbd.2.2.1), by rw [d1'.2.1]; exact hbd.2.2.1⟩,
      ⟨uwF f4 (by rw [d1'.2.2.1]; exact hbd.2.2.2.1), by rw [d1'.2.2.1]; exact hbd.2.2.2.1⟩, ⟨uwF f5 (by rw [d1'.2.2.2.1]; exact hbd.2.2.2.2), by rw [d1'.2.2.2.1]; exact hbd.2.2.2.2⟩, uwF f6 (limbW_lt _ _), uwF f7 (limbW_lt _ _), x2⟩
    have hdvm : ∀ x ∈ vb 48 dv, x ∈ (balancePs c.m0, 288) :: (vb 48 dv ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1)) := fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))
    have hdvm' : ∀ x ∈ vb 48 dv, x ∈ (balancePs c.m0, 288) :: (vb 48 dv ++ (vb 8 ps ++ own1)) := fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    rcases hlf with ⟨⟨l0, l1⟩, l3⟩ | ⟨⟨l1, l3⟩, l4⟩
    · have hn3 := ne_true (has_eval l3 hl.2.1)
      rw [e34, e35] at hn3
      obtain ⟨b2, t2, r2⟩ := W.still hl l1 (by decide)
      have ht := h.terms.move (Eqs.moved (t2.held (held_vb (b := dv) (n := 48) hdvm h.le)))
      exact push_store C ⟨hF.keep b2 ⟨t2.fr, t2.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide), f1, t2.fw hW.left (by decide) (by decide)⟩ (Nat.lt_of_le_of_ne z3 fun e ↦ hn3 (by rw [← hfl, e])) (L1 ht) d1'.2.2.2.2.1 (by rw [hfl]; exact x3) ((r2 _ (by simp)).trans h.r12) ((r2 _ (by simp)).trans h.rbx) x1
        (at_pc hl (beq_iff_eq.mp l0)) hs1 (cont fb)
    · have hn3 := ne_false (has_eval l3 hl.2.1)
      rw [e34, e35] at hn3
      have hn3 := congrArg BitVec.toNat hn3
      rw [nat64 (by omega), nat64 (by omega)] at hn3
      obtain ⟨p1, p2, b2, t2, r2⟩ := W.calls hl l1 (by decide)
      have ht := h.terms.move (Eqs.moved (t2.held (held_vb (b := dv) (n := 48) hdvm h.le)))
      refine fil_grow C hL hF (hfl.trans hn3) ⟨t2.fr.mono (by decide), t2.own⟩ b2 p1 ((regIs_eval hl l4).trans (W.frP _)) (t2.fw z0 (by decide) (by decide)) (t2.fw z1 (by decide) (by decide)) (by rw [hfl]; exact t2.fw z2 (by decide) (by decide)) hs1 hR fun fb' st2 p3 hF2 hr t3 r3 s2 ↦ ?_
      have W3 : Walk k c _ _ _ _ flV _ _ := walkL (i := 2186) (regs := []) (words := []) (ret := 0) (vs := []) hE C.placed (by omega) hF2.held.body.choose_spec (p3.trans p2) trivial trivial
      refine W3.go flV_walk s2 fun lf3 st3 hlf3 hl3 hs3 ↦ ?_
      simp only [flVLf, atStill, Bool.and_eq_true] at hlf3
      obtain ⟨b3, t4, r4⟩ := W3.still hl3 hlf3.2 (by decide)
      have rr : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg st3.data r = reg st1.data r := fun r hr ↦ (r4 r hr).trans (r3 r (by revert hr; cases r <;> simp [calleeSaved]))
      have t34 := t3.more t4 (fun x hx ↦ by simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto) (by decide)
      exact push_store C ⟨hF2.keep b3 ⟨t4.fr, t4.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide), t34.fw f1 (by decide) (by decide), t34.fw (t2.fw hW.left (by decide) (by decide)) (by decide) (by decide)⟩ hr ((L1 ht).keep t34 hdvm' (by decide) (by decide) (rr _ (by simp))) d1'.2.2.2.2.1
        (by rw [hfl]; exact (rr _ (by simp)).trans x3) ((rr _ (by simp)).trans ((r2 _ (by simp)).trans h.r12)) ((rr _ (by simp)).trans ((r2 _ (by simp)).trans h.rbx)) ((rr _ (by simp)).trans x1) (at_pc hl3 (beq_iff_eq.mp hlf3.1)) hs3 (cont fb')

theorem sub1_eval {env : Env} {v : Sym} {n : Nat} (h : v.eval env = BitVec.ofNat 64 (n + 1)) : (sub1S v).eval env = BitVec.ofNat 64 n := by
  simp only [sub1S, Sym.eval, h, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

/-- **All windows** from `j` (1991 to 1958): `filled` is the model's group, or an allocation is refused. -/
theorem windows (C : GrpCtx k Sr c bs buf own1 d1 s0) (S : Src bs buf T own1 d1) (hL : FilLib c Sr) (few : js.length < 2 ^ 64) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (made : ∀ fb ft st', Made c bs buf own1 lines d1 js ps fb ft st'.data → st'.pc = Host.addrOf (k + 1958) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (n j : Nat) (fb : BitVec 64 × Nat) (ft : Nat → BitVec 64 × Nat) (st : MachineState), n + j = js.length → Win c bs buf own1 lines d1 js ps fb ft j [] st.data → st.pc = Host.addrOf (k + 1991) → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro j fb ft st hn h; have := h.range; omega
  | succ n ih =>
    intro j fb ft st hn h hpc hs
    have hj := h.range
    have fin : ∀ dv st', DlEnd c bs buf own1 lines d1 js ps fb ft j dv (dts (blksOf bs js) j (sBlk bs js (j + 1)).terms.size) st'.data → st'.pc = Host.addrOf (k + 2164) → Reaches s0 st' → Eventually (step1 Host.exe) R st' := by
      intro dv st h hpc hs
      refine win_end C S hL h hpc hs hR fun fb ft st h hpc hs ↦ ?_
      obtain ⟨σ1, hb⟩ := h.fil.held.body
      obtain ⟨r, er⟩ : ∃ r, js.length - j = r + 1 + 1 := ⟨js.length - j - 2, by omega⟩
      have hlft := h.left
      rw [er] at hlft
      have W : Walk k c _ _ _ _ fmD _ _ := walkL (i := 1985) (regs := []) (words := [Whir.Rec.Kit.fw 608 (.var 18)]) (ret := 0) (vs := [BitVec.ofNat 64 (r + 1 + 1)]) C.entry C.placed (by have := C.stack; omega) hb hpc trivial ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn hlft)⟩, trivial⟩
      refine W.go fmD_walk hs fun lf st1 hlf hl hs1 ↦ ?_
      simp only [fmDLf, frsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at hlf
      obtain ⟨⟨l1, f1⟩, hlf⟩ := hlf
      obtain ⟨b1, t1, -⟩ := W.still hl l1 (by decide)
      have f1 := W.word hl f1 (by decide) (Nat.zero_le _)
      rw [sub1_eval var_eval] at f1
      have hF := h.fil.keep b1 ⟨t1.fr, t1.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide)
      rcases hlf with ⟨m0, m1⟩ | ⟨m0, m1⟩
      · have h1 := lt_true (has_eval m1 hl.2.1)
        ev at h1
        rw [nat64 (by omega)] at h1
        have h1 : r + 1 + 1 < 3 := h1
        have e : (filledOf (blksOf bs js)).take (j + 2) = filledOf (blksOf bs js) := List.take_of_length_le (by rw [filledOf_length, blksOf_length]; omega)
        rw [e] at hF
        exact made fb ft st1 ⟨hF⟩ (at_pc hl (beq_iff_eq.mp m0)) hs1
      · have h1 := lt_false (has_eval m1 hl.2.1)
        ev at h1
        rw [nat64 (by omega)] at h1
        have h1 : ¬ r + 1 + 1 < 3 := h1
        exact ih (j + 1) fb ft st1 (by omega) ⟨hF, by omega, t1.fw h.pair (by decide) (by decide), by rw [show js.length - (j + 1) = r + 1 by omega]; exact uwF f1 (by omega)⟩ (at_pc hl (beq_iff_eq.mp m0)) hs1
    exact win_start C S hL h hpc hs hR (fun dv st' K hp p s ↦ terms_all C S hL hR fin _ 0 dv st' (Nat.add_zero _) hp K p s) fin

/-- **A group's blocks are made** (1904 to 1958): `filled` is the model's group, or an allocation is refused. -/
theorem group_made {x : BitVec 64} (C : GrpCtx k Sr c bs buf own1 d1 s0) (S : Src bs buf T own1 d1) (hL : FilLib c Sr) (h : First c bs buf own1 lines d1 js ps x st.data) (few : js.length < 2 ^ 64) (hpc : st.pc = Host.addrOf (k + 1904)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (made : ∀ fb ft st', Made c bs buf own1 lines d1 js ps fb ft st'.data → st'.pc = Host.addrOf (k + 1958) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  clone_first C S hL h few hpc hs hR (fun fb ft st' K p s ↦ windows C S hL few hR made _ 0 fb ft st' (Nat.add_zero _) K p s) made

end

#guard_axioms group_made

end

end ProverAsm.Bus.X64.Balance.CutState
