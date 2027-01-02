module

public import ProverAsm.Bus.X64.Balance.Runs.GrpFind
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The groups in `leaf::prove_balance`: their buffer, and the head of the loop over the shapes (directives 1654 to 1827)

`Grps i`: the groups of the first `i` shapes are in the buffer. `grps_start`: from the shapes (1654) to `Grps 0` (1810), or a refused allocation. `shape_head`: from `Grps i` to the search for the first block of shape `i` (1827).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock)

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

@[expose] public section

/-- What the stretch up to 2256 writes of the frame: `scL`, `gcL` and the groups' own words. -/
def grpL : List (Nat × Nat) := [(8, 56), (64, 120), (144, 152), (160, 168), (184, 200), (232, 240), (272, 296), (608, 616), (640, 648), (672, 680), (1136, 1160), (1392, 1416), (2080, 2104)]

/-- The buffer of the groups and the blocks of the first `i` groups. -/
def grBlks (G : Grp) (gs : List (List LeafBlock)) (i : Nat) : List (BitVec 64 × Nat) := vb 24 G.buf ++ (List.range i).flatMap fun g ↦ lbBlocks (G.bufs g) (G.terms g) (gs.getD g []).length

/-- **The groups of the first `i` shapes are made** (directive 1810): `G.shapes` is the shapes' buffer, `G.buf` the groups'. -/
structure Grps [Kraken.Labels] (c : Call) (own0 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (shs : List (Nat × Nat)) (gs : List (List LeafBlock)) (G : Grp) (i : Nat) (m : MachineData) : Prop where
  body : ∃ σ'', Body c σ'' lines (grBlks G gs i ++ (vb 16 G.shapes ++ own0)) 0 m
  stay : Stay c grpL ((balancePs c.m0, 288) :: own0) d0 m
  len : 0 < shs.length ∧ shs.length ≤ G.shapes.2
  shapes : ElemsAt PairAt 16 m.dmem G.shapes.1 shs
  shapesCap : FW c m 640 G.shapes.2
  shapesPtr : FW c m 672 G.shapes.1.toNat
  count : FW c m 112 shs.length
  stop : FW c m 184 (G.shapes.1.toNat + 16 * shs.length)
  buf : G.buf.2 = shs.length ∧ G.buf.1 ≠ 0 ∧ G.buf.1.toNat % 8 = 0
  cap : FW c m 1136 shs.length
  ptr : FW c m 1144 G.buf.1.toNat
  zero : FW c m 1152 0
  ptr2 : FW c m 48 G.buf.1.toNat
  next : FW c m 144 i
  each : ∀ g < i, ∀ h : g < gs.length, LeafBlocksAt m.dmem (off G.buf.1 (24 * g)) (G.bufs g) (G.terms g) gs[g]

end

public section

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ts : BitVec 64 × Nat} {own0 : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d0 m m' : MachineData} {i : Nat} {σ' : RtState} {shs : List (Nat × Nat)} {gs : List (List LeafBlock)} {G : Grp}
  {R : MachineState → Prop}

omit [Host] in
theorem alloc1659 : (1659, some rustAllocLabel) ∈ callsIn balanceCode 0 balanceCode.length := by decide +kernel

/-- **The groups' buffer** (1654 to 1810), or a refused allocation. -/
theorem grps_start (C : GrpCtx k Sr c bs buf own0 d0 s0) (hal : RustAllocSpec c.rt Sr) (h : AtShapes c own0 lines d0 shs ts st.data) (h1 : shs.length ≤ 201) (hpc : st.pc = Host.addrOf (k + 1654)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ G : Grp, G.shapes = ts → ∀ st', Grps c own0 lines d0 shs gs G 0 st'.data → st'.pc = Host.addrOf (k + 1810) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hlen := h.buf.at_.len
  obtain ⟨σ1, hb⟩ := h.buf.at_.body
  have W := walkL (i := 1654) (ret := 1660) (regs := [(.r15, .var 18)]) (words := []) (vs := [reg st.data .r15]) hE C.placed (by omega) hb hpc ⟨rv rfl, trivial⟩ trivial
  refine W.go grA_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [grALf, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩ := hlf
  obtain ⟨p1, p2, b1, t1, -⟩ := W.calls hl l1 (by decide)
  refine b1.rustAlloc C.jobs hal hE (by omega) p1 p2 alloc1659 (n := 24 * shs.length) (by rw [regIs_eval hl l2]; ev; exact h.r15) (by rw [regIs_eval hl l3]; rfl) (by omega) hs1 fun σ2 st2 p3 b2 t2 r2 s2 g2 ↦ ?_
  have hst1 : Stay c (frOf [(0, 0, 8)]) ((balancePs c.m0, 288) :: (vb 16 ts ++ own0)) st.data st2.data := t1.more t2 (fun _ h ↦ h) (by decide)
  have e8 : reg st2.data .rbx = BitVec.ofNat 64 8 := (r2 _ rfl).trans ((regIs_eval hl l4).trans rfl)
  refine alloc_walk (σ2 := σ2) grB_walk (fun own' _ hb' ↦ walkL (i := 1660) (ret := 1762) (regs := [(.rax, .var 18), (.rbx, .lit 8), (.r15, .var 19)]) (words := [Whir.Rec.Kit.fw 112 (.var 20)]) (vs := [reg st2.data .rax, reg st2.data .r15, BitVec.ofNat 64 shs.length]) hE C.placed (by omega) hb' p3
    ⟨rv rfl, e8, rv rfl, trivial⟩ ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn (hst1.fw h.count (by decide) (by decide)))⟩, trivial⟩) rfl b2 g2 s2 hR fun g3 g4 W3 lf3 st3 hlf3 hl3 hs3 ↦ ?_
  simp only [grBq, atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf3
  rcases hlf3 with q0 | ⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩
  · have h0 := congrArg BitVec.toNat (eq_true (has_eval q0 hl3.2.1))
    ev at h0
    simp only [BitVec.toNat_ofNat] at h0
    omega
  · obtain ⟨b3, t3, -⟩ := W3.still hl3 q2 (by decide)
    have z3 := W3.word hl3 q3 (by decide) (Nat.zero_le _)
    have z4 := W3.word hl3 q4 (by decide) (Nat.zero_le _)
    have z5 := W3.word hl3 q5 (by decide) (Nat.zero_le _)
    have z6 := W3.word hl3 q6 (by decide) (Nat.zero_le _)
    have z7 := W3.word hl3 q7 (by decide) (Nat.zero_le _)
    ev at z3 z4 z5 z6 z7
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at z5
    have hst : Stay c [(48, 56), (144, 152), (1136, 1160)] ((balancePs c.m0, 288) :: (vb 16 ts ++ own0)) st.data st3.data := (⟨hst1.fr.mono (by decide), hst1.own⟩ : Stay c [(48, 56), (144, 152), (1136, 1160)] _ _ _).more t3 (sub_cons [_] _) (by decide)
    refine cont ⟨ts, (reg st2.data .rax, shs.length), fun _ ↦ default, fun _ _ ↦ default⟩ rfl st3 ?_ (at_pc hl3 (beq_iff_eq.mp q1)) hs3
    exact {
      body := ⟨σ2, by
        have e : vb 24 (reg st2.data .rax, shs.length) = [(reg st2.data .rax, 24 * shs.length)] := by rw [vb, ite_eq_right (by simp only; omega)]
        show Body c σ2 lines (vb 24 (reg st2.data .rax, shs.length) ++ [] ++ _) 0 _
        rw [e]
        exact b3⟩
      stay := (⟨h.buf.at_.stay.fr.mono (by decide), h.buf.at_.stay.own⟩ : Stay c grpL _ _ _).more hst (sub_cons _ _) (by decide)
      len := hlen
      shapes := fun i hi ↦ pair_same (h.buf.at_.pairs i hi) ((hst.held (.inr ⟨_, List.mem_cons_of_mem _ h.buf.at_.fits, rfl, Nat.le_refl _⟩) : Eqs _ _ ts.1 (16 * ts.2)).sub (by omega))
      shapesCap := hst.fw h.buf.cap (by decide) (by decide)
      shapesPtr := hst.fw h.buf.ptr (by decide) (by decide)
      count := hst.fw h.count (by decide) (by decide)
      stop := hst.fw h.stop (by decide) (by decide)
      buf := ⟨rfl, g3, g4⟩
      cap := z5
      ptr := z6
      zero := z7
      ptr2 := z3
      next := z4
      each := fun _ h ↦ absurd h (Nat.not_lt_zero _) }

/-- **The head of the loop over the shapes** (1810 to 1827): the search for the first block of shape `i` starts. -/
theorem shape_head (C : GrpCtx k Sr c bs buf own0 d0 s0) (hvec : VecOf d0.dmem (bf c.m0 648) buf bs.length) (h : Grps c own0 lines d0 shs gs G i st.data) (hi : i < shs.length) (hpc : st.pc = Host.addrOf (k + 1810)) (hs : Reaches s0 st)
    (cont : ∀ st', Find c bs buf (grBlks G gs i ++ (vb 16 G.shapes ++ own0)) lines st.data shs[i] 0 st'.data → st'.pc = Host.addrOf (k + 1827) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hfew := C.few
  have hlen := h.len
  obtain ⟨σ1, hb⟩ := h.body
  have hpos : 0 < bs.length := by
    obtain ⟨b, hb, -⟩ := C.some16
    exact List.length_pos_of_mem hb
  have hv := hvec.keep (h.stay.eqs (by decide) (by decide))
  obtain ⟨⟨_, -, v2, v3, -⟩, -⟩ := hv
  have v2 : FW c st.data 656 buf.1.toNat := by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt v2
    rwa [bf_off c.m0 648 8] at this
  have v3 : FW c st.data 664 bs.length := by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt v3
    rwa [bf_off c.m0 648 16] at this
  have hm : (G.shapes.1, 16 * G.shapes.2) ∈ grBlks G gs i ++ (vb 16 G.shapes ++ own0) := List.mem_append_right _ (List.mem_append_left _ (by rw [vb, ite_eq_right (by omega)]; exact List.mem_singleton_self _))
  obtain ⟨x1, x2⟩ := h.shapes i hi
  have nb : (BitVec.ofNat 64 bs.length).toNat = bs.length := by rw [BitVec.toNat_ofNat]; omega
  have W := walkR (i := 1810) (ret := 0) (rsN := [(18, 16)]) (regs := []) (words := [Whir.Rec.Kit.fw 664 (.var 19), Whir.Rec.Kit.fw 144 (.var 20), Whir.Rec.Kit.fw 672 (.var 21), Whir.Rec.Kit.fw 656 (.var 22), ⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩])
    (al := [(.bin .add .W64 (.var 21) (.bin .shl .W64 (.var 20) (.lit 4)), 1, 0)]) (os := [])
    (vs := [off G.shapes.1 (16 * i), BitVec.ofNat 64 bs.length, BitVec.ofNat 64 i, G.shapes.1, buf.1, BitVec.ofNat 64 shs[i].1, BitVec.ofNat 64 shs[i].2]) hE C.placed (by omega) hb hpc
    (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact partOf_elem (b := (G.shapes.1, 16 * G.shapes.2)) hm (by decide) (by simp only; omega)) (List.pairwise_singleton _ _) trivial
    ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn v3)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn h.next)⟩, ⟨rfl, by decide, Nat.zero_le _, wv h.shapesPtr⟩, ⟨rfl, by decide, Nat.zero_le _, wv v2⟩,
      ⟨rfl, by decide, Nat.le_refl _, wv (un (by rw [show adr c _ 1 0 = off G.shapes.1 (16 * i) from off_zero _]; exact x1))⟩, ⟨rfl, by decide, Nat.le_refl _, wv (un x2)⟩, trivial⟩
    (fun p hp ↦ by
      obtain rfl := List.mem_singleton.mp hp
      ev
      rw [shl4]
      exact (BitVec.add_zero _).symm) (fun _ h ↦ absurd h List.not_mem_nil)
  have e88 : BitVec.ofNat 64 bs.length * BitVec.ofNat 64 88 = BitVec.ofNat 64 (88 * bs.length) := by rw [← BitVec.ofNat_mul, Nat.mul_comm]
  refine W.go grC_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [grCLf, atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with q0 | ⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩
  · have h0 := of_decide_eq_false (tested_eval q0 hl.2.1)
    ev at h0
    refine absurd (fun e ↦ ?_) h0
    have := congrArg BitVec.toNat (show BitVec.ofNat 64 bs.length = 0 from e)
    rw [nb] at this
    have : bs.length = 0 := this
    omega
  · obtain ⟨b1, t1, -⟩ := W.still hl q2 (by decide)
    refine cont st1 ⟨⟨_, b1⟩, ⟨t1.fr.mono (by decide), t1.own⟩, hpos, rfl, ?_, ?_, (regIs_eval hl q4).trans var_eval, (regIs_eval hl q5).trans var_eval, ?_⟩ (at_pc hl (beq_iff_eq.mp q1)) hs1
    · rw [Nat.mul_zero, off_zero]
      exact (regIs_eval hl q7).trans var_eval
    · rw [regIs_eval hl q3]
      simp only [mul88]
      ev
      rw [e88, BitVec.toNat_ofNat]
      omega
    · rw [regIs_eval hl q6]
      simp only [mul88]
      ev
      rw [e88]

end

#guard_axioms grps_start
#guard_axioms shape_head

end

end ProverAsm.Bus.X64.Balance.CutState
