module

public import ProverAsm.Bus.X64.Balance.Runs.BuiltSum
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The head of a side in `leaf::prove_balance` (directive 915)

`side_head`: from the head of side `l` to the first loop of the sum of its blocks' sizes, or past the blocks (1190) where it has none.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Bus.X64.Balance.Decompose (push pull sideBlks sideLay sideBeta)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Model.Bus.Stages

public section

section
variable [Host] {k Sr : Nat} {c : Call} {F : Fix} {s : BusState} {sp : Sponge} {lines : Nat → BitVec 64 × Nat} {cols : BitVec 64} {buf : BitVec 64 × Nat} {T : Nat → BitVec 64 × Nat} {l i : Nat} {s0 st st2 : MachineState} {m m' : MachineData} {R : MachineState → Prop} {σ' : RtState}

/-- **From the head of side `l`** to the first loop of its sum, or past its blocks. -/
theorem side_head (C : BltLib k Sr c s0) (hl : l < 3) (h : SideAt c F s sp lines cols buf T l st.data) (hpc : st.pc = Host.addrOf (k + 915)) (hs : Reaches s0 st)
    (none : ∀ st2, SideEnd c F s sp lines cols buf T l st2.data → st2.pc = Host.addrOf (k + 1190) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2)
    (b : ∀ st2, SumB c F s sp lines cols buf T l 0 st2.data → st2.pc = Host.addrOf (k + 955) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2)
    (e : ∀ st2, SumC c F s sp lines cols buf T l 0 st2.data → st2.pc = Host.addrOf (k + 1026) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2)
    (d : ∀ st2, SumD c F s sp lines cols buf T l 0 st2.data → st2.pc = Host.addrOf (k + 1052) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hB⟩ := h.blt.glob.base
  have hb := hB.body
  obtain ⟨n, en⟩ : ∃ n, n = (sideBlks c.a l).length := ⟨_, rfl⟩
  have hn : n ≤ 67 := en ▸ side_len hE.call.inputs.bounded hl
  obtain ⟨y0, y1, y2, y3, y4, y5⟩ := h.blt.glob.rows l hl
  let bw : Nat → BitVec 64 := fun t ↦ BitVec.ofNat 64 (wordOf st.data.dmem (bf c.m0 (1888 + 40 + 64 * l + 8 * t)) 8)
  have hbw : ∀ t < 3, FW c st.data (1888 + 40 + 64 * l + 8 * t) (bw t).toNat := fun t ht ↦ wn (hb.word hE (by omega) (by omega))
  have W : Walk k c _ _ _ _ (sdA l) _ _ := walkC (i := 915) (ret := 0) (rsN := []) (vs := [sidePtr c l, BitVec.ofNat 64 n, bf c.m0 (1296 + 32 * l), F.sideW l, BitVec.ofNat 64 16, bw 0, bw 1, bw 2]) (regs := [(.r11, .lit (64 * l)), (.r14, .lit l)])
    (words := wds 0 (1896 + 64 * l) 8 (fun j ↦ .var (18 + j)) ++ wds 0 616 4 (fun _ ↦ .lit 63) ++ wds 0 680 4 (fun _ ↦ .lit 1)) (al := []) (os := [1136]) (ls := []) (vr := []) hE C.placed (by omega) hb hpc (fun _ h ↦ absurd h List.not_mem_nil) .nil
    ⟨h.r11.trans lit_eval.symm, h.r14.trans lit_eval.symm, trivial⟩
    (wordsAt_all fun w hw ↦ (List.mem_append.mp hw).elim (fun hw ↦ (List.mem_append.mp hw).elim
      (wordsAt_wds (o := 1888 + 64 * l) (m := st.data) (by omega) (fun j hj ↦ by
        rw [var_eval, env_vars]
        match j, hj with
        | 0, _ => exact y0
        | 1, _ => rw [show 1888 + 64 * l + 8 * 1 = 1888 + 8 + 64 * l by omega]; exact wn (en ▸ y1)
        | 2, _ => rw [show 1888 + 64 * l + 8 * 2 = 1888 + 16 + 64 * l by omega]; exact y2
        | 3, _ => rw [show 1888 + 64 * l + 8 * 3 = 1888 + 24 + 64 * l by omega]; exact y3
        | 4, _ => rw [show 1888 + 64 * l + 8 * 4 = 1888 + 32 + 64 * l by omega]; exact wn y4
        | 5, _ => rw [show 1888 + 64 * l + 8 * 5 = 1888 + 40 + 64 * l + 8 * 0 by omega]; exact hbw 0 (by decide)
        | 6, _ => rw [show 1888 + 64 * l + 8 * 6 = 1888 + 40 + 64 * l + 8 * 1 by omega]; exact hbw 1 (by decide)
        | 7, _ => rw [show 1888 + 64 * l + 8 * 7 = 1888 + 40 + 64 * l + 8 * 2 by omega]; exact hbw 2 (by decide)) w)
      (wordsAt_wds (o := 608) (m := st.data) (by omega) (fun j hj ↦ by rw [lit_eval]; exact wn (h.blt.glob.w63 j hj)) w))
      (wordsAt_wds (o := 672) (m := st.data) (by omega) (fun j hj ↦ by rw [lit_eval]; exact wn (h.blt.glob.w1 j hj)) w))
    (fun _ h ↦ absurd h List.not_mem_nil) (by decide) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  have v19 : (Sym.var 19).eval ((sdA l).envAt k (pG c.m0 [sidePtr c l, BitVec.ofNat 64 n, bf c.m0 (1296 + 32 * l), F.sideW l, BitVec.ofNat 64 16, bw 0, bw 1, bw 2]) st.data) = BitVec.ofNat 64 n := var_eval
  have v18 : (Sym.var 18).eval ((sdA l).envAt k (pG c.m0 [sidePtr c l, BitVec.ofNat 64 n, bf c.m0 (1296 + 32 * l), F.sideW l, BitVec.ofNat 64 16, bw 0, bw 1, bw 2]) st.data) = sidePtr c l := var_eval
  refine W.go (sdA_walk l hl) hs fun lf st2 hlf hll hs2 ↦ ?_
  have keep : ∀ i, sdAKeep i l lf = true → st2.pc = Host.addrOf (k + i) ∧ (0 < n → SumAt c F s sp lines cols buf T l st2.data) ∧ SideAt c F s sp lines cols buf T l st2.data := fun i hk ↦ by
    simp only [sdAKeep, atStill, Bool.and_eq_true] at hk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩, l6⟩, l7⟩, l8⟩, l9⟩, l10⟩, l11⟩, l12⟩ := hk
    obtain ⟨b2, t2, r2⟩ := W.still hll l2 (by decide)
    have hh : SideAt c F s sp lines cols buf T l st2.data := ⟨h.blt.walked C b2 t2 (by decide), (r2 _ (by simp)).trans h.r9, (r2 _ (by simp)).trans h.r10, (regIs_eval hll l3).trans lit_eval, (regIs_eval hll l4).trans lit_eval⟩
    refine ⟨at_pc hll (beq_iff_eq.mp l1), fun h0 ↦ ⟨hh, by rw [← en]; exact h0, ?_, ?_, by rw [← en]; exact (regIs_eval hll l5).trans v19, (regIs_eval hll l6).trans v18, (regIs_eval hll l7).trans var_eval, (regIs_eval hll l8).trans var_eval⟩, hh⟩
    · have := W.word hll l9 (by omega) (Nat.zero_le _)
      rw [var_eval] at this
      exact this
    · have g : ∀ {o j : Nat} {x : BitVec 64}, frIs (sdA l) o (.var j) lf = true → pG c.m0 [sidePtr c l, BitVec.ofNat 64 n, bf c.m0 (1296 + 32 * l), F.sideW l, BitVec.ofNat 64 16, bw 0, bw 1, bw 2] j = x → FW c st2.data o x.toNat := fun h e ↦ by
        have := W.word hll h (by omega) (Nat.zero_le _)
        rw [var_eval, env_vars, e] at this
        exact this
      refine (moved_words (a := bf c.m0 (1888 + 40 + 64 * l)) (n := 24) fun t ht ↦ ⟨(bw t).toNat, ?_, ?_⟩).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) y5
      · rw [bf_off]; exact hbw t (by omega)
      · rw [bf_off]
        obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
        · exact g l10 rfl
        · exact g l11 rfl
        · exact g l12 rfl
  have vz : ∀ r q, vIs lf r ((List.replicate q 0).map Sym.lit) = true → Lan4 (st2.data.zmms.get512 r) ∧ lsum (st2.data.zmms.get512 r) = 0 := fun r q h ↦ zero_lanes (hll.1.vregs _ _ (beq_iff_eq.mp h))
  have vl : ∀ r ns, vIs lf r (ns.map Sym.lit) = true → Lits ns (st2.data.zmms.get512 r) := fun r q h ↦ lits_ok.mpr (hll.1.vregs _ _ (beq_iff_eq.mp h))
  have e0 : sumK c.a l 0 = 0 := rfl
  simp only [sdALf, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ((⟨h1, h2⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, m0⟩, m1⟩, m2⟩, m3⟩, m10⟩, m11⟩) | ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, m0⟩, m4⟩, m5⟩) | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  · obtain ⟨p, -, q⟩ := keep _ h1
    have hz := of_decide_eq_false (tested_eval h2 hll.2.1)
    rw [v19] at hz
    have hz : n = 0 := by
      have := congrArg BitVec.toNat (not_not.mp hz)
      rwa [nat64 (by omega)] at this
    refine none st2 ⟨?_, q.r9, q.r10, q.r11, q.r14⟩ p hs2
    rw [← en, hz]
    refine ⟨q.blt.glob, q.blt.blocks, q.blt.num, q.blt.ptr, fun i hi ↦ ?_⟩
    have := q.blt.lens i hi
    by_cases e : i = l
    · rw [lensN, ite_eq_right (by omega)] at this
      rw [lensN, ite_eq_left (by omega), lenOf_eq _ _ hi, ite_eq_left (by rw [e, ← en, hz])]
      exact this
    · have e : lensN c.a s (l + 1) i = lensN c.a s l i := by
        unfold lensN
        by_cases h : i < l
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      rw [e]
      exact this
  · obtain ⟨p, q, -⟩ := keep _ h1
    have h17 := ge_true (has_eval h3 hll.2.1)
    rw [v19, lit_eval, nat64 (by omega), nat64 (by decide)] at h17
    have er := remS_eval (m := 15) (.inl rfl) v19 (by omega)
    have hr : rm n 16 + 16 ≤ n := by unfold rm; split <;> omega
    obtain ⟨z0, y0⟩ := vz _ 2 m0
    obtain ⟨z1, y1⟩ := vz _ 2 m1
    obtain ⟨z2, y2⟩ := vz _ 2 m2
    obtain ⟨z3, y3⟩ := vz _ 2 m3
    refine b st2 ⟨q (by omega), by rw [← en]; omega, ?_, by rw [← en]; exact (regIs_eval hll h5).trans er, by rw [← en]; exact (regIs_eval hll h7).trans v19, by rw [← en]; exact (regIs_eval hll h4).trans (minus_eval v19 er (by omega)), ⟨z0, z1, z2, z3⟩, ?_, vl _ [63, 63, 63, 63] m10, vl _ [1, 1, 1, 1] m11⟩ p hs2
    · rw [regIs_eval hll h6, plus_eval, v18, lit_eval]
    · rw [y0, y1, y2, y3, e0]; decide
  · obtain ⟨p, q, -⟩ := keep _ h1
    have h17 := ge_true (has_eval h3 hll.2.1)
    rw [v19, lit_eval, nat64 (by omega), nat64 (by decide)] at h17
    have er := remS_eval (m := 3) (.inr rfl) v19 (by omega)
    have hr : rm n 4 + 4 ≤ n := by unfold rm; split <;> omega
    obtain ⟨z0, y0⟩ := vz _ 1 m0
    refine e st2 ⟨q (by omega), by rw [← en]; omega, ?_, ?_, by rw [← en]; exact (regIs_eval hll h4).trans (minus_eval v19 er (by omega)), z0, by rw [y0, e0]; rfl, vl _ [63, 63, 63, 63] m4, vl _ [1, 1, 1, 1] m5⟩ p hs2
    · rw [regIs_eval hll h6, plus_eval, v18, lit_eval]; exact BitVec.add_comm _ _
    · rw [regIs_eval hll h5, minus, ← en, Nat.zero_add]
      simp only [Sym.eval] at v19 er ⊢
      rw [er, v19, ProverAsm.Bus.X64.LayoutOf.DyingNext.sub_eq]
  · obtain ⟨p, q, -⟩ := keep _ h1
    have hz := of_decide_eq_true (tested_eval h2 hll.2.1)
    rw [v19] at hz
    have hz : 0 < n := Nat.pos_of_ne_zero fun e ↦ hz (congrArg (BitVec.ofNat 64) e)
    refine d st2 ⟨q hz, by rw [← en]; exact hz, ?_, by rw [← en]; exact (regIs_eval hll h4).trans v19, (regIs_eval hll h5).trans lit_eval⟩ p hs2
    rw [regIs_eval hll h3, plus_eval, v18, lit_eval]; exact BitVec.add_comm _ _

end

end

end ProverAsm.Bus.X64.Balance.CutState
