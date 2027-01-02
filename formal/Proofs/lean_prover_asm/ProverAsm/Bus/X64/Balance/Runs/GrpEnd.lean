module

public import ProverAsm.Bus.X64.Balance.Runs.FilWin
public import ProverAsm.Bus.X64.Balance.Runs.GrpEnter
public import ProverAsm.Bus.X64.Balance.Runs.GrpStart
public import ProverAsm.Contract.Sort.Hole
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Contract.Prove.ProgressUp
import ProverAsm.Bus.X64.Sort.InsBlocks.Spec
import ProverAsm.Bus.X64.Sort.MainB.Closed
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The groups of `leaf::prove_balance` (directives 1584 to 2280)

`group_end`: a made group is moved to the groups' buffer (1958 to 1810, or to 2256 after the last). `groups_all`: all groups. `groups_step`: from the levels' buffers (1584) to the groups (2280).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort ProverAsm.Contract.Bus.Balance
open ProverAsm.Contract.Bus.BalanceCallees (TasksIt TasksItAt)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock Term sortedOf)
open ProverAsm.Model.Sort (stableSort)
open ProverAsm.Bus.X64.Balance.Steps (filledOf filledOf_length group_eq)
open ProverAsm.Model.Bus.Stages ProverAsm.Statement.Bus.X64 LeanVM.Protocol.Compile

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, pG_30, pG_31, pG_32, pG_33, pG_34, pG_35, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

@[expose] public section

/-- `f` with `x` at `n`. -/
def putAt {α : Type} (f : Nat → α) (n : Nat) (x : α) (j : Nat) : α := if j = n then x else f j

/-- The buffers with group `i`'s. -/
def Grp.put (G : Grp) (i : Nat) (fb : BitVec 64 × Nat) (ft : Nat → BitVec 64 × Nat) : Grp := { G with bufs := putAt G.bufs i fb, terms := putAt G.terms i ft }

/-- The blocks of the first `i` groups. -/
def grIn (G : Grp) (gs : List (List LeafBlock)) (i : Nat) : List (BitVec 64 × Nat) := (List.range i).flatMap fun g ↦ lbBlocks (G.bufs g) (G.terms g) (gs.getD g []).length

end

public section

section
variable {G : Grp} {gs : List (List LeafBlock)} {i : Nat} {fb : BitVec 64 × Nat} {ft : Nat → BitVec 64 × Nat}

theorem putAt_same {α : Type} {f : Nat → α} {n : Nat} {x : α} : putAt f n x n = x := ite_eq_left rfl
theorem putAt_lt {α : Type} {f : Nat → α} {n j : Nat} {x : α} (h : j < n) : putAt f n x j = f j := ite_eq_right (by omega)

/-- The blocks of one group more. -/
theorem grBlks_put : (grBlks (G.put i fb ft) gs (i + 1)).Perm (lbBlocks fb ft (gs.getD i []).length ++ grBlks G gs i) := by
  have e : (List.range i).flatMap (fun g ↦ lbBlocks ((G.put i fb ft).bufs g) ((G.put i fb ft).terms g) (gs.getD g []).length) = grIn G gs i := by
    simp only [List.flatMap, grIn]
    congr 1
    exact List.map_congr_left fun j hj ↦ by
      have hj := List.mem_range.mp hj
      show lbBlocks (putAt G.bufs i fb j) (putAt G.terms i ft j) _ = _
      rw [putAt_lt hj, putAt_lt hj]
  unfold grBlks
  rw [List.range_succ, List.flatMap_append, e, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  show (vb 24 G.buf ++ (grIn G gs i ++ lbBlocks (putAt G.bufs i fb i) (putAt G.terms i ft i) _)).Perm _
  rw [putAt_same, putAt_same, ← List.append_assoc]
  exact List.perm_append_comm

theorem gr_mem {g : Nat} (hg : g < i) {x : BitVec 64 × Nat} (hx : x ∈ lbBlocks (G.bufs g) (G.terms g) (gs.getD g []).length) : x ∈ grIn G gs i := List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, hx⟩

/-- The blocks beside one of them. -/
theorem mid_ne {A B : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (h : (A ++ b :: B).Nodup) : ∀ x ∈ A ++ B, x ∈ A ++ b :: B ∧ x ≠ b := fun x hx ↦ by
  obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp h
  rcases List.mem_append.mp hx with h | h
  · exact ⟨List.mem_append_left _ h, n3 x h _ List.mem_cons_self⟩
  · exact ⟨List.mem_append_right _ (List.mem_cons_of_mem _ h), fun e ↦ (List.nodup_cons.mp n2).1 (e ▸ h)⟩

theorem mul24_eval [Host] {env : Env} {v w : Sym} {p : BitVec 64} {n : Nat} (h : v.eval env = p) (hw : w.eval env = BitVec.ofNat 64 n) : (Sym.bin .add .W64 v (.bin .mul .W64 (.bin .add .W64 w (.bin .mul .W64 w (.lit 2))) (.lit 8))).eval env = off p (24 * n) := by
  simp only [Sym.eval, h, hw, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq]
  rw [show (2#64) = BitVec.ofNat 64 2 from rfl, show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, show (n + n * 2) * 8 = 24 * n by omega]

end

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ps fb ts : BitVec 64 × Nat} {T ft : Nat → BitVec 64 × Nat} {own0 : List (BitVec 64 × Nat)} {s0 st sg : MachineState} {lines : Nat → BitVec 64 × Nat} {d0 m m' : MachineData} {σ' : RtState} {js : List Nat} {i : Nat} {shs : List (Nat × Nat)}
  {gs : List (List LeafBlock)} {G : Grp} {R : MachineState → Prop}

/-- **A made group** goes to the groups' buffer, and its pointers are freed (1958 to 1810, or to 2256 after the last). -/
theorem group_end (C : GrpCtx k Sr c bs buf own0 d0 s0) (hfree : FreeSpec c.rt Sr) (hG : Grps c own0 lines d0 shs gs G i sg.data) (hi : i < shs.length) (few : shs.length < 2 ^ 57) (hgs : gs.length = shs.length) (h : Made c bs buf (grBlks G gs i ++ (vb 16 G.shapes ++ own0)) lines sg.data js ps fb ft st.data) (hgi : gs.getD i [] = filledOf (blksOf bs js))
    (hpc : st.pc = Host.addrOf (k + 1958)) (hs : Reaches s0 st) (next : ∀ st', Grps c own0 lines d0 shs gs (G.put i fb ft) (i + 1) st'.data → i + 1 < shs.length → st'.pc = Host.addrOf (k + 1810) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (last : ∀ st', Grps c own0 lines d0 shs gs (G.put i fb ft) (i + 1) st'.data → i + 1 = shs.length → st'.pc = Host.addrOf (k + 2256) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨own1, eo⟩ : ∃ own1, own1 = grBlks G gs i ++ (vb 16 G.shapes ++ own0) := ⟨_, rfl⟩
  have hF := h.fil
  rw [← eo] at hF
  obtain ⟨z0, z1, z2, z3, z4⟩ := hF.hdr
  have hlen := hF.held.len
  have hpos := hF.pos
  obtain ⟨fs, efs⟩ : ∃ fs, fs = filledOf (blksOf bs js) := ⟨_, rfl⟩
  rw [← efs] at hF z2 z3 hpos hgi
  obtain ⟨σ1, hb⟩ := hF.held.body
  have evb : [] ++ lbBlocks fb ft fs.length ++ (vb 8 ps ++ own1) = lbBlocks fb ft fs.length ++ (ps.1, 8 * ps.2) :: own1 := by rw [vb_pos (by omega)]; rfl
  rw [evb] at hb
  have hpl := (ProverAsm.Whir.Open.own_live hb.call (List.mem_append_right _ List.mem_cons_self)).2.2.2.1
  simp only at hpl
  have W : Walk k c _ _ _ _ fmE _ _ := walkG free_symF (l := "free") (i := 1958) (rsN := []) (regs := []) (words := [Whir.Rec.Kit.fw 2096 (.var 19), Whir.Rec.Kit.fw 2080 (.var 20), Whir.Rec.Kit.fw 2088 (.var 21), Whir.Rec.Kit.fw 96 (.var 22), Whir.Rec.Kit.fw 160 (.var 23)]) (ret := 1970) (al := []) (os := []) (vs := [gotAddr "free", BitVec.ofNat 64 fs.length, BitVec.ofNat 64 fb.2, fb.1, BitVec.ofNat 64 ps.2, ps.1]) hE C.placed (by omega) hb hpc rfl (fun _ h ↦ absurd h List.not_mem_nil) .nil trivial
    ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn z2)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn z0)⟩, ⟨rfl, by decide, Nat.zero_le _, wv z1⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn hF.held.cap)⟩, ⟨rfl, by decide, Nat.zero_le _, wv hF.held.ptr⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W.go fmE_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [fmELf, frsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at hlf
  obtain ⟨⟨f1, f2, f3⟩, hlf⟩ := hlf
  have f1 := W.word hl f1 (by decide) (Nat.zero_le _)
  have f2 := W.word hl f2 (by decide) (Nat.zero_le _)
  have f3 := W.word hl f3 (by decide) (Nat.zero_le _)
  rw [var_eval] at f1 f2 f3
  have f1 : FW c st1.data 272 fb.2 := uwF f1 (by omega)
  have f2 : FW c st1.data 280 fb.1.toNat := f2
  have f3 : FW c st1.data 288 fs.length := uwF f3 (by omega)
  rcases hlf with ⟨-, l2⟩ | ⟨⟨l1, -⟩, l3⟩
  · have h0 := eq_true (has_eval l2 hl.2.1)
    ev at h0
    have h0 := congrArg BitVec.toNat h0
    rw [nat64 (by omega)] at h0
    have h0 : ps.2 = 0 := h0
    omega
  obtain ⟨p1, p2, b1, t1, -⟩ := W.calls hl l1 (by decide)
  refine b1.free (b := (ps.1, 8 * ps.2)) hfree hE (by omega) p1 ((regIs_eval hl l3).trans var_eval) hs1 fun σ2 st2 p3 b2 t2 r2 s2 ↦ ?_
  have W2 : Walk k c _ _ _ _ fmF _ _ := walkL (i := 1970) (regs := []) (words := []) (ret := 0) (vs := []) hE C.placed (by omega) b2 (p3.trans p2) trivial trivial
  refine W2.go fmF_walk s2 fun lf2 st3 hlf2 hl2 hs3 ↦ ?_
  simp only [fmFLf, atStill, Bool.and_eq_true] at hlf2
  obtain ⟨b3, t3, -⟩ := W2.still hl2 hlf2.2 (by decide)
  have p4 := at_pc hl2 (beq_iff_eq.mp hlf2.1)
  have t23 := t2.more t3 (fun _ h ↦ h) (by decide)
  have f1 := t23.fw f1 (by decide) (by decide)
  have f2 := t23.fw f2 (by decide) (by decide)
  have f3 := t23.fw f3 (by decide) (by decide)
  have t13 : Stay c [(0, 0), (272, 296)] ((balancePs c.m0, 288) :: (lbBlocks fb ft fs.length ++ own1)) st.data st3.data := (⟨t1.fr.mono (by decide), t1.own.sub fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ ((List.mem_append.mp hx).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h))⟩ : Stay c [(0, 0), (272, 296)] _ _ _).more t23 (fun _ h ↦ h) (by decide)
  have tA : Stay c gcL ((balancePs c.m0, 288) :: own1) sg.data st3.data := hF.held.stay.more t13 (fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)) (by decide)
  -- The group's place in the groups' buffer.
  have hbuf := hG.buf
  have eB : lbBlocks fb ft fs.length ++ own1 = lbBlocks fb ft fs.length ++ (G.buf.1, 24 * G.buf.2) :: (grIn G gs i ++ (vb 16 G.shapes ++ own0)) := by
    rw [eo, grBlks, vb_pos (b := G.buf) (by omega), grIn]
    simp only [List.cons_append, List.nil_append]
  have b3' := b3
  rw [eB] at b3'
  have hgm : (G.buf.1, 24 * G.buf.2) ∈ lbBlocks fb ft fs.length ++ own1 := by rw [eB]; exact List.mem_append_right _ List.mem_cons_self
  have hne : ∀ x ∈ lbBlocks fb ft fs.length ++ (grIn G gs i ++ (vb 16 G.shapes ++ own0)), x ∈ lbBlocks fb ft fs.length ++ own1 ∧ x ≠ (G.buf.1, 24 * G.buf.2) := by rw [eB]; exact mid_ne (ProverAsm.Whir.Open.own_nodup b3'.call)
  have hgo : (G.buf.1, 24 * G.buf.2) ∈ own1 := by rw [eo]; exact List.mem_append_left _ (List.mem_append_left _ (vb_mem (by omega)))
  have W4 : Walk k c _ _ _ _ fmG _ _ := walkR (i := 1798) (rsN := [(18, 24)]) (regs := []) (words := [Whir.Rec.Kit.fw 144 (.var 19), Whir.Rec.Kit.fw 288 (.var 20), Whir.Rec.Kit.fw 48 (.var 21), Whir.Rec.Kit.fw 272 (.var 22), Whir.Rec.Kit.fw 280 (.var 23), Whir.Rec.Kit.fw 112 (.var 24)]) (ret := 0) (al := [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var 19) (.bin .mul .W64 (.var 19) (.lit 2))) (.lit 8)), 1, 0)]) (os := [272]) (vs := [off G.buf.1 (24 * i), BitVec.ofNat 64 i, BitVec.ofNat 64 fs.length, G.buf.1, BitVec.ofNat 64 fb.2, fb.1, BitVec.ofNat 64 shs.length]) hE C.placed (by omega) b3 p4
    (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨Nat.zero_lt_succ 23, _, hgm, 24 * i, rfl, show 24 * i + 24 ≤ 24 * G.buf.2 by omega⟩) (List.pairwise_singleton _ _) trivial
    ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn (tA.fw hG.next (by decide) (by decide)))⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn f3)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (tA.fw hG.ptr2 (by decide) (by decide))⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn f1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv f2⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn (tA.fw hG.count (by decide) (by decide)))⟩, trivial⟩
    (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      exact (mul24_eval var_eval var_eval).trans (BitVec.add_zero _).symm) (by decide)
  refine W4.go fmG_walk hs3 fun lf4 st4 hlf4 hl4 hs4 ↦ ?_
  simp only [fmGLf, wordsIn, frsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hlf4
  obtain ⟨⟨⟨l1, g1⟩, w0, w1, w2⟩, hst⟩ := hlf4
  obtain ⟨b4, t4, o4, -⟩ := W4.wrote (p := G.buf.1) (N := 24 * G.buf.2) (x := off G.buf.1 (24 * i)) (n := 24) (j := 0) hl4 l1 (by decide) rfl hgm (by decide) rfl (by omega)
  have t4 := t4 _ hne
  have g1 := W4.word hl4 g1 (by decide) (Nat.zero_le _)
  have w0 := W4.word hl4 w0 (by decide) (Nat.le_refl 1)
  have w1 := W4.word hl4 w1 (by decide) (Nat.le_refl 1)
  have w2 := W4.word hl4 w2 (by decide) (Nat.le_refl 1)
  rw [add1_nat var_eval] at g1
  rw [var_eval] at w0 w1 w2
  have w0 : WordAt st4.data.dmem (off (off G.buf.1 (24 * i)) 0) 8 (BitVec.ofNat 64 fb.2).toNat := w0
  rw [off_zero] at w0
  have hup : ∀ x ∈ (balancePs c.m0, 288) :: (grIn G gs i ++ (vb 16 G.shapes ++ own0)), x ∈ (balancePs c.m0, 288) :: own1 := fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (by
    rw [eo, grBlks, List.append_assoc]
    exact List.mem_append_right _ hx)
  have hup2 : ∀ x ∈ (balancePs c.m0, 288) :: (grIn G gs i ++ (vb 16 G.shapes ++ own0)), x ∈ (balancePs c.m0, 288) :: (lbBlocks fb ft fs.length ++ (grIn G gs i ++ (vb 16 G.shapes ++ own0))) := fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  have tB : Stay c grpL ((balancePs c.m0, 288) :: (grIn G gs i ++ (vb 16 G.shapes ++ own0))) sg.data st4.data := (⟨tA.fr.mono (by decide), tA.own.sub hup⟩ : Stay c grpL _ _ _).more t4 hup2 (by decide)
  have f : ∀ {o v : Nat}, FW c sg.data o v → clear gcL o 8 = true → clear [(144, 152)] o 8 = true → o + 8 ≤ 2528 → FW c st4.data o v := fun h h1 h2 h3 ↦ t4.fw (tA.fw h h1 h3) h2 h3
  have t14 : Stay c [(0, 0), (144, 152), (272, 296)] ((balancePs c.m0, 288) :: lbBlocks fb ft fs.length) st.data st4.data := (⟨t13.fr.mono (by decide), t13.own.sub fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)⟩ : Stay c [(0, 0), (144, 152), (272, 296)] _ _ _).more t4
    (fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)) (by decide)
  have hat := hF.at_
  obtain ⟨⟨⟨_, -, -, -, -, -, hr3⟩, -⟩, hw, -⟩ := id hat
  have hA : LeafBlocksAt st4.data.dmem (off G.buf.1 (24 * i)) fb ft fs := blocks_moved hat ⟨⟨fb.2, uw w0 (by omega), wordU w1, uw w2 (by omega), z3, by omega, hr3.1, hr3.2⟩, uw w0 (by omega)⟩ hw
    ((Eqs.moved (t14.held (.inr ⟨(fb.1, 88 * fb.2), List.mem_cons_of_mem _ (List.mem_append_left _ (vb_mem (by omega))), rfl, Nat.le_refl _⟩) : Eqs _ _ fb.1 (88 * fb.2))).head (by omega))
    fun g hg ↦ Eqs.moved (t14.held (held_vb (b := ft g) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (mem_lb hg hx)) (Nat.le_refl _)))
  have hsh : Eqs sg.data.dmem st4.data.dmem G.shapes.1 (16 * G.shapes.2) := tB.held (held_vb (b := G.shapes) (n := 16) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hx))) (Nat.le_refl _))
  have hgb : Eqs sg.data.dmem st3.data.dmem G.buf.1 (24 * G.buf.2) := tA.held (.inr ⟨_, List.mem_cons_of_mem _ hgo, rfl, Nat.le_refl _⟩)
  have hlenG := hG.len
  have b5 : Body c σ2 lines (grBlks (G.put i fb ft) gs (i + 1) ++ (vb 16 G.shapes ++ own0)) 0 st4.data := b4.perm (by
    rw [eo, ← hgi]
    exact (List.Perm.append_right _ grBlks_put).trans (by rw [List.append_assoc]))
  have K : Grps c own0 lines d0 shs gs (G.put i fb ft) (i + 1) st4.data := {
    body := ⟨_, b5⟩
    stay := hG.stay.more tB (fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hx))) (by decide)
    len := hlenG
    shapes := fun g hg ↦ ⟨(hsh.sub (o := 16 * g) (k := 8) (by omega)).usize (hG.shapes g hg).1, by
      have h2 := (hG.shapes g hg).2
      rw [off_add] at h2 ⊢
      exact (hsh.sub (o := 16 * g + 8) (k := 8) (by omega)).usize h2⟩
    shapesCap := f hG.shapesCap (by decide) (by decide) (by decide)
    shapesPtr := f hG.shapesPtr (by decide) (by decide) (by decide)
    count := f hG.count (by decide) (by decide) (by decide)
    stop := f hG.stop (by decide) (by decide) (by decide)
    buf := hbuf
    cap := f hG.cap (by decide) (by decide) (by decide)
    ptr := f hG.ptr (by decide) (by decide) (by decide)
    zero := f hG.zero (by decide) (by decide) (by decide)
    ptr2 := f hG.ptr2 (by decide) (by decide) (by decide)
    next := uwF g1 (by omega)
    each := fun g hg hg' ↦ by
      show LeafBlocksAt _ (off G.buf.1 (24 * g)) (putAt G.bufs i fb g) (putAt G.terms i ft g) _
      rcases Nat.lt_or_ge g i with h0 | h0
      · rw [putAt_lt h0, putAt_lt h0]
        refine leafBlocks_same (hG.each g h0 hg') (fun q hq ↦ ?_) tB.own fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (gr_mem h0 (by rw [List.getD_eq_getElem _ _ hg']; exact hb)))
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (o4 _ (by omega) (by omega)).trans (hgb _ (by omega))
      · obtain rfl : g = i := by omega
        rw [putAt_same, putAt_same, ← List.getD_eq_getElem _ [] hg', hgi]
        exact hA }
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hst
  have e19 : (add1 (.var 19)).eval (fmG.envAt k (pG c.m0 [off G.buf.1 (24 * i), BitVec.ofNat 64 i, BitVec.ofNat 64 fs.length, G.buf.1, BitVec.ofNat 64 fb.2, fb.1, BitVec.ofNat 64 shs.length]) st3.data) = BitVec.ofNat 64 (i + 1) := add1_nat var_eval
  rcases hst with ⟨m1, m2⟩ | ⟨m1, m2⟩
  · have h1 := eq_true (has_eval m2 hl4.2.1)
    rw [e19, var_eval] at h1
    have h1 := congrArg BitVec.toNat h1
    have h1 : (BitVec.ofNat 64 (i + 1)).toNat = (BitVec.ofNat 64 shs.length).toNat := h1
    rw [nat64 (by omega), nat64 (by omega)] at h1
    exact last st4 K h1 (at_pc hl4 (beq_iff_eq.mp m1)) hs4
  · have h1 := eq_false (has_eval m2 hl4.2.1)
    rw [e19, var_eval] at h1
    exact next st4 K (Nat.lt_of_le_of_ne hi fun e ↦ h1 (by rw [e]; rfl)) (at_pc hl4 (beq_iff_eq.mp m1)) hs4

/-- **All groups** from shape `i` (1810 to 2256), or a refused allocation. -/
theorem groups_all (C : GrpCtx k Sr c bs buf own0 d0 s0) (S : Src bs buf T own0 d0) (hL : FilLib c Sr) (hsorts : BlockSorts c.rt Sr) (hvec : VecOf d0.dmem (bf c.m0 648) buf bs.length) (few : shs.length < 2 ^ 57) (hex : ∀ sh ∈ shs, ∃ b ∈ bs, (b.kappa, b.rows) = sh)
    (hgs : gs = shs.map (ProverAsm.Model.Bus.Leaves.group bs)) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (last : ∀ G' st', G'.shapes = ts → Grps c own0 lines d0 shs gs G' shs.length st'.data → st'.pc = Host.addrOf (k + 2256) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (n i : Nat) (G : Grp) (st : MachineState), n + i = shs.length → i < shs.length → G.shapes = ts → Grps c own0 lines d0 shs gs G i st.data → st.pc = Host.addrOf (k + 1810) → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro i G st hn hi; omega
  | succ n ih =>
    intro i G st hn hi eG hG hpc hs
    have hgl : gs.length = shs.length := by rw [hgs, List.length_map]
    have hgi : gs.getD i [] = ProverAsm.Model.Bus.Leaves.group bs shs[i] := by rw [List.getD_eq_getElem _ _ (by rw [hgl]; exact hi)]; simp only [hgs, List.getElem_map]
    have up : ∀ b ∈ own0, b ∈ grBlks G gs i ++ (vb 16 G.shapes ++ own0) := fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
    have C1 := C.later up hG.stay
    have S1 := S.later C up hG.stay
    have hoff1 : Offs st.data.dmem buf.1 bs := fun j hj ↦ by
      have := (S1.at_ j hj).2.2.1
      rwa [List.getD_eq_getElem _ _ hj] at this
    have hsh : shs[i].1 < 2 ^ 64 ∧ shs[i].2 < 2 ^ 64 := ⟨(hG.shapes i hi).1.1, (hG.shapes i hi).2.1⟩
    have fewb := C.few
    -- A group with its first buffer.
    have go : ∀ js ps x st', First c bs buf (grBlks G gs i ++ (vb 16 G.shapes ++ own0)) lines st.data js ps x st'.data → js.length < 2 ^ 64 → blksOf bs js = sortedOf bs shs[i] → st'.pc = Host.addrOf (k + 1904) → Reaches s0 st' → Eventually (step1 Host.exe) R st' := fun js ps x st' h h2 h3 hpc' hs' ↦
      group_made C1 S1 hL h h2 hpc' hs' hR fun fb ft st2 K p s ↦ group_end (sg := st) C hL.free hG hi few hgl K (by rw [hgi, group_eq, h3]; rfl) p s (fun st3 K3 h4 p3 s3 ↦ ih (i + 1) (G.put i fb ft) st3 (by omega) h4 eG K3 p3 s3) fun st3 K3 h4 p3 s3 ↦ last (G.put i fb ft) st3 eG (h4 ▸ K3) p3 s3
    refine shape_head C hvec hG hi hpc hs fun st1 F1 p1 s1 ↦ ?_
    refine find_first C1 hsh (hex _ (List.getElem_mem hi)) hR (fun j ps st2 K p2 s2 ↦ ?_) (fun j ps st2 K p2 s2 ↦ ?_) _ 0 st1 rfl F1 p1 s1
    · refine fil_one C1 K p2 s2 hR fun x st3 K3 p3 s3 ↦ go [j] ps x st3 K3 (by decide : 1 < 2 ^ 64) (by rw [← sorted_refs, K.one, show stableSort _ [j] = [j] from List.mergeSort_singleton _]; rfl) p3 s3
    · refine collect_ptrs C1 hsh hR (fun ps st3 K3 p3 s3 ↦ ?_) _ j ps st2 rfl K p2 s2
      refine ptrs_sorted C1 hoff1 hsorts K3 p3 s3 fun js st4 K4 p4 s4 ↦ ?_
      exact fil_alloc C1 K4 p4 s4 hR fun x st5 K5 p5 s5 ↦ go js ps x st5 K5 (wordU K4.count).1 K4.sorted p5 s5

/-- **The groups are built** (2256 to 2280). -/
theorem groups_done {F : Fix} {B : Blk} {V : Lev} {s : BusState} {sp : Sponge} {lines0 : Nat → BitVec 64 × Nat} (C : GrpCtx k Sr c (lbsOf c.a s) B.buf (own4 c F B V s) d0 s0) (h0 : AtLevels c F B V s sp σ' lines0 d0) (few : (shapesM c.a s).length < 2 ^ 57) (hG : Grps c (own4 c F B V s) lines d0 (shapesM c.a s) (groupsM c.a s) G (shapesM c.a s).length st.data)
    (hsp : G.shapes.1 ≠ 0) (hpc : st.pc = Host.addrOf (k + 2256)) (hs : Reaches s0 st) (cont : ∀ σ' st', AtGroups c F B V G s sp σ' lines st'.data → st'.pc = Host.addrOf (k + 2280) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨n, en⟩ : ∃ n, n = (shapesM c.a s).length := ⟨_, rfl⟩
  have hgl : (groupsM c.a s).length = n := by rw [en, groupsM, List.length_map]
  have hbuf := hG.buf
  have hlen := hG.len
  have hnp := hG.next
  obtain ⟨σ1, hb⟩ := hG.body
  have hsm : (G.shapes.1, 16 * G.shapes.2) ∈ grBlks G (groupsM c.a s) (shapesM c.a s).length ++ (vb 16 G.shapes ++ own4 c F B V s) := List.mem_append_right _ (List.mem_append_left _ (vb_mem (by omega)))
  have hgm : (G.buf.1, 24 * G.buf.2) ∈ grBlks G (groupsM c.a s) (shapesM c.a s).length ++ (vb 16 G.shapes ++ own4 c F B V s) := List.mem_append_left _ (List.mem_append_left _ (vb_mem (by omega)))
  have hws : NoWrap G.shapes.1 (16 * G.shapes.2) := (ProverAsm.Whir.Open.own_live hb.call hsm).2.1
  have hwg : NoWrap G.buf.1 (24 * G.buf.2) := (ProverAsm.Whir.Open.own_live hb.call hgm).2.1
  have W : Walk k c _ _ _ _ fmH _ _ := walkL (i := 2256) (regs := []) (words := [Whir.Rec.Kit.fw 1136 (.var 18), Whir.Rec.Kit.fw 1144 (.var 19), Whir.Rec.Kit.fw 112 (.var 20), Whir.Rec.Kit.fw 672 (.var 21), Whir.Rec.Kit.fw 184 (.var 22)]) (ret := 2281) (vs := [BitVec.ofNat 64 n, G.buf.1, BitVec.ofNat 64 n, G.shapes.1, BitVec.ofNat 64 (G.shapes.1.toNat + 16 * n)]) hE C.placed (by omega) hb hpc trivial
    ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn (en ▸ hG.cap))⟩, ⟨rfl, by decide, Nat.zero_le _, wv hG.ptr⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn (en ▸ hG.count))⟩, ⟨rfl, by decide, Nat.zero_le _, wv hG.shapesPtr⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn (en ▸ hG.stop))⟩, trivial⟩
  refine W.go fmH_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [fmHLf, regsAre, frsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨⟨⟨l0, l1⟩, x1, x2⟩, y1⟩, y2⟩, f1, f2, f3, f4, -, f6, -, f8, f9, f10⟩ := hlf
  obtain ⟨b1, t1, -⟩ := W.still hl l1 (by decide)
  have f1 := W.word hl f1 (by decide) (Nat.zero_le _)
  have f2 := W.word hl f2 (by decide) (Nat.zero_le _)
  have f3 := W.word hl f3 (by decide) (Nat.zero_le _)
  have f4 := W.word hl f4 (by decide) (Nat.zero_le _)
  have f6 := W.word hl f6 (by decide) (Nat.zero_le _)
  have f8 := W.word hl f8 (by decide) (Nat.zero_le _)
  have f9 := W.word hl f9 (by decide) (Nat.zero_le _)
  have f10 := W.word hl f10 (by decide) (Nat.zero_le _)
  have y1 := W.byte hl y1 (by decide) (by rw [W.regions]; exact (by decide : 1496 < 2456 + 16 + 64))
  have y2 := W.byte hl y2 (by decide) (by rw [W.regions]; exact (by decide : 1544 < 2456 + 16 + 64))
  rw [var_eval] at f1 f2 f3 f4 f6 f9
  ev at f8 f10 y1 y2
  have f1 : FW c st1.data 816 n := uwF f1 (by omega)
  have f2 : FW c st1.data 824 G.buf.1.toNat := f2
  have f3 : FW c st1.data 832 n := uwF f3 (by omega)
  have f4 : FW c st1.data 1392 G.shapes.1.toNat := f4
  have f6 : FW c st1.data 1408 G.buf.1.toNat := f6
  have f8 : FW c st1.data 1424 0 := f8
  have f9 : FW c st1.data 1432 n := uwF f9 (by omega)
  have f10 : FW c st1.data 1440 0 := f10
  have uf : ∀ {o v : Nat}, FW c st1.data (1392 + o) v → UsizeAt st1.data.dmem (off (bf c.m0 1392) o) v := fun h ↦ by rw [bf_off]; exact wordU h
  have T : Stay c [(8, 56), (64, 120), (144, 152), (160, 168), (184, 200), (232, 240), (272, 296), (608, 616), (640, 648), (672, 680), (816, 840), (1136, 1160), (1392, 1448), (1488, 1489), (1536, 1537), (2080, 2104)] ((balancePs c.m0, 288) :: own4 c F B V s) d0 st1.data :=
    (⟨hG.stay.fr.mono (by decide), hG.stay.own⟩ : Stay c [(8, 56), (64, 120), (144, 152), (160, 168), (184, 200), (232, 240), (272, 296), (608, 616), (640, 648), (672, 680), (816, 840), (1136, 1160), (1392, 1448), (1488, 1489), (1536, 1537), (2080, 2104)] _ _ _).more t1
      (fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hx))) (by decide)
  have b2 : Body c σ1 lines (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s))) 0 st1.data := b1.perm (by
    refine (List.Perm.of_eq (List.append_assoc _ _ _).symm).trans ?_
    refine (List.perm_append_comm (l₁ := own4 c F B V s)).trans ?_
    obtain ⟨X, eX⟩ : ∃ X, X = grIn G (groupsM c.a s) n := ⟨_, rfl⟩
    have e1 : G.blocks (groupsM c.a s) = vb 16 G.shapes ++ (vb 24 G.buf ++ X) := by rw [Grp.blocks, hgl, eX, grIn, List.append_assoc]
    have e2 : grBlks G (groupsM c.a s) (shapesM c.a s).length = vb 24 G.buf ++ X := by rw [grBlks, ← en, eX, grIn]
    rw [e1, e2, ← List.append_assoc (vb 24 G.buf ++ X) (vb 16 G.shapes)]
    exact List.Perm.append_right _ List.perm_append_comm)
  have hmem : ∀ b ∈ B.blocks c.a s ++ levBlocks V (levels0 c.a s), b ∈ (balancePs c.m0, 288) :: own4 c F B V s := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hb)
  have hv : VecOf st1.data.dmem (bf c.m0 816) G.buf n := by
    have e : G.buf.2 = n := hbuf.1.trans en.symm
    exact vecOf_words (by rw [e]; exact f1) f2 f3 (by rw [e]) (by rw [e]; omega) hbuf.2
  have hGr : GroupsOk c G (shapesM c.a s) (groupsM c.a s) st1.data := by
    refine ⟨t1.fw hG.shapesCap (by decide) (by decide), t1.fw hG.shapesPtr (by decide) (by decide), ⟨hlen.2, fun i hi ↦ ?_⟩, ⟨by rw [hgl]; exact hv, hwg⟩, fun g hg ↦ ?_⟩
    · have e : Eqs st.data.dmem st1.data.dmem G.shapes.1 (16 * G.shapes.2) := t1.held (.inr ⟨_, List.mem_cons_of_mem _ hsm, rfl, Nat.le_refl _⟩)
      have h2 := (hG.shapes i hi).2
      rw [off_add] at h2
      exact ⟨(e.sub (o := 16 * i) (k := 8) (by omega)).usize (hG.shapes i hi).1, (e.sub (o := 16 * i + 8) (k := 8) (by omega)).usize h2⟩
    · have e : Eqs st.data.dmem st1.data.dmem G.buf.1 (24 * G.buf.2) := t1.held (.inr ⟨_, List.mem_cons_of_mem _ hgm, rfl, Nat.le_refl _⟩)
      have hg' : g < (shapesM c.a s).length := by rw [← en, ← hgl]; exact hg
      exact leafBlocks_same (hG.each g hg' hg) (e.sub (by omega)) t1.own fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (gr_mem hg' (by rw [List.getD_eq_getElem _ _ hg]; exact hb))))
  refine cont σ1 st1 ⟨h0.base.keep hE b2 ⟨T.fr, T.own.sub fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hx)⟩ (by decide), h0.blocks.keep hE T (h0.base.body.inputs_same hE b1) (fun b hb ↦ hmem b (List.mem_append_left _ hb)) (by decide),
    h0.levels.keep T (fun b hb ↦ hmem b (List.mem_append_right _ hb)) (by decide), hGr, (regIs_eval hl x1).trans (W.frP _), (regIs_eval hl x2).trans (W.frP _), ?_⟩ (at_pc hl (beq_iff_eq.mp l0)) hs1
  refine ⟨wordU f4, uf f6, uf f8, uf (by rw [← en]; exact f9), uf f10, Nat.zero_le _, ?_, ?_, hsp, by rw [hgl, en], ?_, ?_, fun i hi ↦ (hGr.shapes.2 i hi).1, fun i hi ↦ ?_⟩
  · rw [bf_off]
    exact one_byte y1
  · rw [bf_off]
    exact one_byte y2
  · show NoWrap G.shapes.1 _
    unfold NoWrap at hws ⊢
    omega
  · show NoWrap G.buf.1 _
    unfold NoWrap at hwg ⊢
    rw [hgl]
    omega
  · obtain ⟨⟨⟨_, -, -, h3, -⟩, -⟩, -⟩ := hGr.each i hi
    rwa [off_add] at h3

theorem filLib_of {S0 Sw offS : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) : FilLib c (S0 + 15072) := by
  obtain ⟨-, -, hcp, -, -, -, hmal, -, hre, -, hfr, -⟩ := hB.contracts.1
  have hp := placed_at hB (d := 10) (i := 13) rfl rfl
  exact ⟨ProverAsm.Contract.Prove.Progress.rustAllocSpec_up (rustAlloc_of hB) (by omega), hcp.up (by omega), hfr.up (by omega), term_grow (placed_at hB (d := 0) (i := 75) rfl rfl) hp (hmal.up (by omega)) (hre.up (by omega)), block_grow (placed_at hB (d := 0) (i := 68) rfl rfl) hp (hmal.up (by omega)) (hre.up (by omega))⟩

/-- **The two sorts of the blocks' pointers**, with the stack that the larger one needs. -/
theorem blockSorts_of {S0 Sw offS S : Nat} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : S0 + 7512 ≤ S) : BlockSorts c.rt S where
  few ps key hn σ := by
    obtain ⟨_, hp⟩ := placed_at hB (d := 0) (i := 65) rfl rfl
    have h := blocks_hole (l := insertionBlocksLabel) (S := S) (n0 := 2) (n1 := 201) (fun rt σ ps key _ ↦ ProverAsm.Bus.X64.Sort.InsBlocks.insertion_blocks_nostop (rt := rt) hp σ ps key) c.rt
    exact fun m hm ↦ h σ ps key m ⟨hm.1, hn, hm.2⟩
  many ps key hn σ := by
    obtain ⟨-, -, hcp, -⟩ := hB.contracts.1
    have h := ProverAsm.Bus.X64.Sort.MainB.driftsort_closed (rt := c.rt) (S := S) (n1 := 201)
      ⟨placed_at hB (d := 0) (i := 66) rfl rfl, placed_at hB (d := 0) (i := 67) rfl rfl, placed_at hB (d := 0) (i := 64) rfl rfl, placed_at hB (d := 0) (i := 63) rfl rfl⟩
      (placed_at hB (d := 0) (i := 72) rfl rfl) hcp hS (by decide)
    exact fun m hm ↦ h σ ps key m ⟨hm.1, hn, hm.2⟩

/-- **From the levels' buffers to the groups** (1584 to 2280), or a refused allocation. -/
theorem groups_step {S0 Sw offS : Nat} {F : Fix} {B : Blk} {V : Lev} {s : BusState} {sp : Sponge} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (h : AtLevels c F B V s sp σ' lines st.data)
    (hpc : st.pc = Host.addrOf (k + 1584)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st') (cont : ∀ G σ' st', AtGroups c F B V G s sp σ' lines st'.data → st'.pc = Host.addrOf (k + 2280) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have C := grpCtx_of (s0 := s0) hB hp hS hE h
  have hL := filLib_of hB
  have hat := h.blocks.blocks
  have few : (shapesM c.a s).length ≤ 201 := Nat.le_trans (shapes_length _) C.few
  have S : Src (lbsOf c.a s) B.buf B.terms (own4 c F B V s) st.data := ⟨fun j hj ↦ by rw [List.getD_eq_getElem _ _ hj]; exact (hat.2.2 j hj).1, fun j hj ↦ ⟨by rw [List.getD_eq_getElem _ _ hj]; exact (hat.2.2 j hj).2.2, fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (mem_lb hj hb)))⟩,
    fun j hj ↦ ProverAsm.Model.Bus.Leaves.onto_leafBlocks (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)⟩
  refine shapes_step hB hp hS hE h hpc hs hR fun ts st1 K1 p1 s1 ↦ ?_
  refine grps_start (gs := groupsM c.a s) C hL.alloc K1 few p1 s1 hR fun G eG st2 K2 p2 s2 ↦ ?_
  refine groups_all C S hL (blockSorts_of hB (by omega)) hat.1 (by omega) (fun sh hsh ↦ ?_) rfl hR (fun G' st3 e3 K3 p3 s3 ↦ groups_done C h (by omega) K3 (by rw [e3]; exact K1.buf.at_.buf.1) p3 s3 (cont G')) _ 0 G st2 (Nat.add_zero _) K2.len.1 eG K2 p2 s2
  obtain ⟨b, hb, -, e⟩ := mem_shapes.mp hsh
  exact ⟨b, hb, e⟩

end

#guard_axioms groups_step

end

end ProverAsm.Bus.X64.Balance.CutState
