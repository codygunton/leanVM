module

public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowWalksState
public meta import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Calls
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.SumsState
import ProverX64V3Clmul.KeccakGkr.Skip.Task

/-!
# A task's head on the machine (x86-64): what its walks start from

The definitions and facts of `Task` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.FieldE (F192 F192Unreduced)

@[expose] public section

/-- **The job's bytes as the body sees them**, from memory `d0`, with the worker's slot at `sl`. -/
structure Jb [Host] (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) (E : PartEnv) (M : PartModel) (sl : BitVec 64) : Prop where
  grp : Grp L S' C d0 E.order E.starts M.ord M.st
  ptr : Ptr1 L S' C d0 sl E.fold E.groups E.order E.starts
  wgt : ∀ t < M.tasks, Ptr2 L S' C d0 E.fold E.weightsV E.weights M.nW t (M.wt t)
  slP : wordAt d0 (sl + BitVec.ofNat 64 8) = L.pl
  slL : wordAt d0 (sl + BitVec.ofNat 64 16) = BitVec.ofNat 64 1
  slS : wordAt d0 (sl + BitVec.ofNat 64 56) = L.sums
  slN : wordAt d0 (sl + BitVec.ofNat 64 64) = BitVec.ofNat 64 1536
  lyP : wordAt d0 (E.fold + BitVec.ofNat 64 0) = E.layer
  rLy : Rg L S' C d0 E.layer 32
  roP : wordAt d0 (E.layer + BitVec.ofNat 64 8) = E.rounds
  roL : wordAt d0 (E.layer + BitVec.ofNat 64 16) = BitVec.ofNat 64 M.rounds.length
  wiP : wordAt d0 (E.layer + BitVec.ofNat 64 24) = E.wit
  rWi : Rg L S' C d0 E.wit 88
  wrt : wordAt d0 (E.wit + BitVec.ofNat 64 80) = BitVec.ofNat 64 M.written
  lg : wordOf d0 (E.wit + BitVec.ofNat 64 64) 1 = M.lg ∧ M.lg < 64
  rRo : ∀ q < M.rounds.length, Rg L S' C d0 (E.rounds + BitVec.ofNat 64 (8 * q)) 8 ∧ wordAt d0 (E.rounds + BitVec.ofNat 64 (8 * q)) = BitVec.ofNat 64 (M.rounds.getD q 0) ∧
    M.rounds.getD q 0 < 2 ^ 64
  wit : WitLayer.WitAt E.wit M.V d0
  witFp : ∀ q, WitLayer.WitFp E.wit M.V q → C.Rd q ∧ ¬ L.Loc S' q ∧ (d0.get? q).isSome
  blk : ∀ t < M.tasks, WitLayer.HasBlock M.V (M.rounds.getD (t / M.held) 0) (t % M.held)
  fit : M.tasks < 2 ^ 64 ∧ M.written < 2 ^ 64

/-- The frame's words that the tasks' loop keeps. -/
def tskW (fo sl stp : BitVec 64) : List (Nat × BitVec 64) := (8, fo) :: (16, sl) :: (296, stp) :: masks

/-- What a task's head writes in the frame. -/
def flHead : List (Nat × Nat) := [(0, 8), (24, 32), (304, 320)]

/-- **The claim at the head of task `t`**, with the sums `acc`. -/
structure TskI [Host] (L : Lay) (S' k : Nat) (d0 : DataMem) (fo sl rb stp : BitVec 64) (acc : ℕ → F192Unreduced) (t : Nat) (st : MachineState) : Prop where
  at_ : At L S' k d0 84 st
  rdx : reg st.data .rdx = BitVec.ofNat 64 1
  r13 : reg st.data .r13 = fo
  rbx : reg st.data .rbx = sl
  r14 : reg st.data .r14 = BitVec.ofNat 64 t
  r12 : reg st.data .r12 = stp
  rbp : reg st.data .rbp = rb
  fw : Fw L (tskW fo sl stp) st.data.dmem
  sums : SumsAt L acc st.data.dmem

end

public section

theorem tskW_avoids {fo sl stp : BitVec 64} {fl : List (Nat × Nat)} (h : avoids fl ([8, 16, 296] ++ (List.range 4).flatMap fun j ↦ [7584 + 8 * j, 7616 + 8 * j]) = true) :
    avoids fl ((tskW fo sl stp).map Prod.fst) = true := h

theorem PartModel.held_pos {M : PartModel} {t : Nat} (ht : t < M.tasks) : 0 < M.held :=
  Nat.pos_of_ne_zero fun e ↦ by rw [PartModel.tasks, e, Nat.mul_zero] at ht; omega

theorem PartModel.div_lt {M : PartModel} {t : Nat} (ht : t < M.tasks) : t / M.held < M.rounds.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)

theorem Jb.held_lt [Host] {L : Lay} {S' : Nat} {C : Conf} {d0 : DataMem} {E : PartEnv} {M : PartModel} {sl : BitVec 64} (J : Jb L S' C d0 E M sl) : M.held < 2 ^ 64 := by
  have h2lg : 2 ^ M.lg < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) J.lg.2
  have := J.fit.2
  have h3 : 2 ^ M.lg / 512 < 2 ^ 63 := by omega
  unfold PartModel.held PartModel.nBlocks
  split <;> omega

section
variable [Host] {L : Lay} {S' k : Nat} {C : Conf} {d0 : DataMem} {E : PartEnv} {M : PartModel} {sl rb stp : BitVec 64}

/-- **A division** by RSI, RDX zero. -/
theorem div_step {w : Width} {i : Nat} (hw : w = .W32 ∨ w = .W64) (hc : [divDir w .rsi].IsInfixAt Host.prog (k + i)) {s0 : MachineState} (h0 : At L S' k d0 i s0)
    (rdx : reg s0.data .rdx = BitVec.ofNat 64 0) (hb : low w (reg s0.data .rsi) ≠ 0) {a b : Nat} (hq : udivW w (reg s0.data .rax) (reg s0.data .rsi) = BitVec.ofNat 64 a)
    (hr : umodW w (reg s0.data .rax) (reg s0.data .rsi) = BitVec.ofNat 64 b) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 (i + 1) s1 → Kr [.rax, .rdx] s0.data s1.data → reg s1.data .rax = BitVec.ofNat 64 a → reg s1.data .rdx = BitVec.ofNat 64 b →
      Chg L S' [] s0.data.dmem s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  obtain ⟨m, pc⟩ := s0
  obtain rfl : pc = _ := h0.pc
  let env : Env := { Env.ofMachine m [] (fun j ↦ if j = 0 then udivW w (reg m .rax) (reg m .rsi) else umodW w (reg m .rax) (reg m .rsi)) 0 with roRegions := [] }
  have hm : Match env (initRo [] [] [] [] [] []) m := match_ofMachine_ro (m := m) (regions := [])
    (vars := fun j ↦ if j = 0 then udivW w (reg m .rax) (reg m .rsi) else umodW w (reg m .rax) (reg m .rsi)) (ret := 0) (ro := []) (sregions := []) (known := []) (labels := [])
    (bounds := []) (aliases := []) trivial trivial trivial trivial trivial
  have hwf : env.WFRo := ⟨fun _ _ _ h ↦ (nomatch h), fun _ _ _ h ↦ (nomatch h), fun _ _ _ _ _ _ _ _ h ↦ (nomatch h)⟩
  have hkr : allRegs.all (fun r ↦ r == .rax || r == .rdx || (afterDiv 0 1 (initRo [] [] [] [] [] [])).reg r == some (.reg r)) = true := by decide +kernel
  refine Eventually.thenR C.lift (step_divAcc (env := env) (i := 0) (j := 1) hw hc hm (by show low w (reg m .rdx) = 0; rw [rdx]; exact low_zero w) hb rfl rfl) fun s1 ⟨h1, h2⟩ ↦ ?_
  have hsame : ∀ q, s1.data.dmem.get? q = m.dmem.get? q := fun q ↦ h2.sameOutside_within (lim := []) hwf rfl q fun ⟨_, h, _⟩ ↦ (nomatch h)
  have hch : Chg L S' [] m.dmem s1.data.dmem := fun q _ _ ↦ hsame q
  have hr' : ∀ g, g ≠ .rax → g ≠ .rdx → reg s1.data g = reg m g := fun g e1 e2 ↦ by
    have := List.all_eq_true.1 hkr g (mem_allRegs g)
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    exact h2.regs g _ (this.resolve_left fun h ↦ h.elim (fun e ↦ e1 (Reg64.eq_of_beq e)) fun e ↦ e2 (Reg64.eq_of_beq e))
  refine cont s1 ⟨h1, (hr' .rsp (by decide) (by decide)).trans h0.rsp, h2.df.trans h0.df, h0.live.step (fun q hq ↦ by rw [hsame]; exact hq) hch limNil_ok⟩ (fun g _ hg ↦ ?_)
    ((h2.regs .rax (.var 0) rfl).trans hq) ((h2.regs .rdx (.var 1) rfl).trans hr) hch
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at hg
  exact hr' g (by rintro rfl; exact absurd hg.1 (by decide)) (by rintro rfl; exact absurd hg.2 (by decide))

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
