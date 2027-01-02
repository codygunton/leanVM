module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.TaskWalks
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Sums
public import ProverAsm.Model.KeccakGkr.Callees.BucketSums
import ProverX64V3Clmul.KeccakGkr.Skip.Task
import ProverAsm.Heavy

/-!
# A task's head on the machine (x86-64)

- `Jb`: the job's bytes as the body sees them. `TskI`: the claim at the head of a task.
- `div_step`, `head_step` (`84 → 123`): `held`, the round and the block's number.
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

/-- **A task's head** (`84 → 123`): the witness, the round and the block's number. -/
theorem head_step (B : Body L S' C k d0) (J : Jb L S' C d0 E M sl) {acc : ℕ → F192Unreduced} {t : Nat} (ht : t < M.tasks) {s0 : MachineState} (h : TskI L S' k d0 E.fold sl rb stp acc t s0)
    {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 123 s1 → reg s1.data .rdi = E.wit → reg s1.data .rsi = BitVec.ofNat 64 (M.rounds.getD (t / M.held) 0) → reg s1.data .rdx = BitVec.ofNat 64 (t % M.held) →
      reg s1.data .rbx = sl → reg s1.data .rbp = rb → Chg L S' (frl flHead) s0.data.dmem s1.data.dmem →
      Fw L ((0, L.sums) :: (24, 1536#64) :: (304, BitVec.ofNat 64 (t + 1)) :: (312, BitVec.ofNat 64 t) :: tskW E.fold sl stp) s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hg := B.geo
  have h0 := h.at_
  have hheld := M.held_pos ht
  have hq := M.div_lt ht
  have ht64 : t < 2 ^ 64 := Nat.lt_trans ht J.fit.1
  have hlg := J.lg.2
  have h2lg : 2 ^ M.lg < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hlg
  have hh64 := J.held_lt
  let rs : List Rk := [.fx E.fold 24, .fx E.layer 32, .fx E.wit 88, .fx sl 72]
  have hT : tskT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact J.ptr.rFo
      · exact J.rLy
      · exact J.rWi
      · exact J.ptr.rSl
    · simp [rs, Rk.Off]
    · rcases i with _ | _ | _ | _ | i <;> simp [rs, tskT] at h ⊢
  have l1 : (Sym.load 1 0 8).eval (tskT.env L rs s0.data 0) = E.layer := J.ptr.rFo.ld rfl h0.live (by decide) J.lyP
  have l2 : (Sym.load 2 24 8).eval (tskT.env L rs s0.data 0) = E.wit := J.rLy.ld rfl h0.live (by decide) J.wiP
  have l3 : Ev (tskT.env L rs s0.data 0) (.load 3 80 8) M.written := J.rWi.ld rfl h0.live (by decide) J.wrt
  have l4 : Ev (tskT.env L rs s0.data 0) (.load 3 64 1) M.lg := (env_load (x := .fx E.wit 88) rfl).trans
    (congrArg (BitVec.ofNat 64) ((J.rWi.wo (o := 64) (s := 1) h0.live (by decide)).trans J.lg.1))
  have l5 : (Sym.load 4 56 8).eval (tskT.env L rs s0.data 0) = L.sums := J.ptr.rSl.ld rfl h0.live (by decide) J.slS
  have l6 : (Sym.load 4 64 8).eval (tskT.env L rs s0.data 0) = BitVec.ofNat 64 1536 := J.ptr.rSl.ld rfl h0.live (by decide) J.slN
  have e14 : Ev (tskT.env L rs s0.data 0) (.reg .r14) t := h.r14
  have hsh := ((Ev.lit (env := tskT.env L rs s0.data 0) 1).shlV (l4.zx8 (by omega)) hlg).shr (m := 9) (by omega) (by decide)
  have eh : Ev (tskT.env L rs s0.data 0) heldS M.held := by
    have := l3.add (Ev.ite (.lit 1) (.lit 0) (l3.ult hsh J.fit.2 (by omega)))
    unfold PartModel.held PartModel.nBlocks
    rw [Nat.one_mul] at this
    refine Eq.trans this (congrArg (BitVec.ofNat 64) ?_)
    by_cases hlt : M.written < 2 ^ M.lg / 512 <;> simp [hlt]
  refine tskT.go hg B.cs B.code h0.live hT (by decide) h0.rsp (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wTsk (fun lf hlf ↦ ?_) h0.pc
    fun lf hlf s1 hL ↦ ?_
  · obtain rfl := List.mem_singleton.1 hq
    exact h.rdx
  · simp only [tskT, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [env_base (x := .fx E.fold 24) rfl]; exact h.r13.trans (BitVec.add_zero _).symm
    · rw [env_base (x := .fx E.layer 32) rfl]; exact l1.trans (BitVec.add_zero _).symm
    · rw [env_base (x := .fx E.wit 88) rfl]; exact l2.trans (BitVec.add_zero _).symm
    · rw [env_base (x := .fx sl 72) rfl]; exact h.rbx.trans (BitVec.add_zero _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> trivial
  have q1 := eh.eq (.lit 0) hh64 (by decide)
  obtain ⟨G, gx1, gx2⟩ := tsk_regs
  -- what both divisions start from
  have com : lf.S ∈ [wTsk.S1, wTsk.S2] → Kr [.rax, .rcx, .rdx, .rsi, .rdi] s0.data s1.data ∧ reg s1.data .rcx = E.layer ∧ reg s1.data .rdx = BitVec.ofNat 64 0 ∧
      reg s1.data .rsi = BitVec.ofNat 64 M.held ∧ reg s1.data .rdi = E.wit ∧ Chg L S' (frl [(0, 8), (24, 32)]) s0.data.dmem s1.data.dmem ∧
      L.w s1.data.dmem 0 0 = L.sums ∧ L.w s1.data.dmem 0 24 = 1536#64 := fun hS ↦ by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := G _ hS
    refine ⟨hL.kr g1, (hL.reg g2).trans l1, hL.reg g3, (hL.reg g4).trans eh, (hL.reg g5).trans l2, hL.chg g6 fun p hp ↦ ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨0, 0, 320, rfl, (0, 0, 8), by decide, rfl, by decide, by decide⟩
      · exact ⟨0, 0, 320, rfl, (0, 24, 32), by decide, rfl, by decide, by decide⟩
    · rw [hL.fr (u := 0) (by decide), g7]; exact l5
    · rw [hL.fr (u := 24) (by decide), g8]; exact l6
  have ok32 : LimOk (frl [(0, 8), (24, 32)]) := fun p hp ↦ by
    simp only [frl, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩
  -- after the division
  have rnd : ∀ {lv : List Leaf} {i : Nat} (s2 : MachineState), runZ code jumps [123, 1961] 0 i rndT.tpl.S = some lv →
      (∀ lf ∈ lv, ∃ j, lf.stop = .at j) → (∀ lf ∈ lv, (lf.S ∈ [wR64.S0, wR32.S1] ∧ lf.stop = .at 123) ∨ ∃ x, (SBool.cmp .ult .W64 (.reg .rax) (.load 1 16 8), false) ∈ lf.conds ∨
        ((SBool.cmp .ult .W64 (.reg .rax) (.load 1 16 8)).not, true) ∈ lf.conds ∧ x = ()) → At L S' k d0 i s2 →
      Kr [.rax, .rcx, .rdx, .rsi, .rdi] s0.data s2.data → reg s2.data .rcx = E.layer → reg s2.data .rdx = BitVec.ofNat 64 (t % M.held) → reg s2.data .rax = BitVec.ofNat 64 (t / M.held) →
      reg s2.data .rdi = E.wit → Chg L S' (frl [(0, 8), (24, 32)]) s0.data.dmem s2.data.dmem → L.w s2.data.dmem 0 0 = L.sums → L.w s2.data.dmem 0 24 = 1536#64 → Eventually C.tr P s2 := by
    intro lv i s2 hw hst hlv h2 k2 c2 d2 a2 di2 hc2 w0 w24
    obtain ⟨rR1, rR2, rR3⟩ := J.rRo _ hq
    let rs : List Rk := [.fx E.layer 32, .fx (E.rounds + BitVec.ofNat 64 (8 * (t / M.held))) 8]
    have hT : rndT.Ok L S' C d0 rs := by
      refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
      · simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact J.rLy
        · exact rR1
      · simp [rs, Rk.Off]
      · rcases i with _ | _ | i <;> simp [rs, rndT] at h ⊢
    have m1 : (Sym.load 1 8 8).eval (rndT.env L rs s2.data 0) = E.rounds := J.rLy.ld rfl h2.live (by decide) J.roP
    have m2 : Ev (rndT.env L rs s2.data 0) (.load 1 16 8) M.rounds.length := J.rLy.ld rfl h2.live (by decide) J.roL
    have m3 : (Sym.load 2 0 8).eval (rndT.env L rs s2.data 0) = BitVec.ofNat 64 (M.rounds.getD (t / M.held) 0) := rR1.ld rfl h2.live (by decide) (by rw [BitVec.add_zero]; exact rR2)
    have eax : Ev (rndT.env L rs s2.data 0) (.reg .rax) (t / M.held) := a2
    have hlen : M.rounds.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hheld) J.fit.1
    have hc := eax.ult m2 (by omega) hlen
    refine rndT.go hg B.cs B.code h2.live hT (by decide) h2.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) hw
      (fun lf hlf ↦ by obtain ⟨j, e⟩ := hst lf hlf; rw [e]; trivial) h2.pc fun lf hlf s3 hL ↦ ?_
    · simp only [rndT, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [env_base (x := .fx E.layer 32) rfl]; exact c2.trans (BitVec.add_zero _).symm
      · rw [env_base (x := .fx (E.rounds + BitVec.ofNat 64 (8 * (t / M.held))) 8) rfl]
        refine (Ev.ptr (env := rndT.env L rs s2.data 0) m1 (eax.mul 8)).trans ?_
        rw [Nat.mul_comm]
        exact (BitVec.add_zero _).symm
    rcases hlv lf hlf with ⟨hS, hs⟩ | ⟨_, hx | ⟨hx, -⟩⟩
    · obtain ⟨g1, g2, g3, g4, g5⟩ := rnd_regs _ hS
      have kr := hL.kr g1
      have hc3 : Chg L S' (frl [(304, 320)]) s2.data.dmem s3.data.dmem := hL.chg g3 fun p hp ↦ by
        obtain rfl := List.mem_singleton.1 hp
        exact ⟨0, 0, 320, rfl, (0, 304, 320), List.mem_singleton_self _, rfl, by decide, by decide⟩
      have e14 : Ev (rndT.env L rs s2.data 0) (.reg .r14) t := (k2 .r14 (by decide) rfl).trans h.r14
      have hc13 : Chg L S' (frl flHead) s0.data.dmem s3.data.dmem := (hc2.mono fun p hp ↦ ⟨p, by
        simp only [frl, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> decide, rfl, Nat.le_refl _, Nat.le_refl _⟩).join
        (hc3.mono fun p hp ↦ ⟨p, by rw [List.mem_singleton.1 hp]; decide, rfl, Nat.le_refl _, Nat.le_refl _⟩)
      refine cont s3 (hL.at' hs g1 h2.df h2.live hc3 fun p hp ↦ by obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide⟩) ((kr .rdi (by decide) rfl).trans di2)
        ((hL.reg g2).trans m3) ((kr .rdx (by decide) rfl).trans d2) (((kr .rbx (by decide) rfl).trans (k2 .rbx (by decide) rfl)).trans h.rbx)
        (((kr .rbp (by decide) rfl).trans (k2 .rbp (by decide) rfl)).trans h.rbp) hc13 ?_
      have f3 : Fw L [(0, L.sums), (24, 1536#64)] s3.data.dmem := hg.fw (fl := [(304, 320)]) (ol := []) (.cons (.cons (l := []) (fun _ h ↦ (nomatch h)) w24) w0) hc3
        (by show avoids _ [0, 24] = true; decide) (by decide) fun _ h ↦ (nomatch h)
      have f0 : Fw L (tskW E.fold sl stp) s3.data.dmem := hg.fw (fl := flHead) (ol := []) h.fw hc13 (tskW_avoids (by decide)) (by decide) fun _ h ↦ (nomatch h)
      exact .cons (.cons (.cons (.cons f0 ((hL.fr (u := 312) (by decide)).trans (by rw [g5]; exact e14))) ((hL.fr (u := 304) (by decide)).trans (by rw [g4]; exact e14.add (.lit 1))))
        (f3 (24, 1536#64) (by simp))) (f3 (0, L.sums) (by simp))
    · have := hc.symm.trans (condAt hL.conds hx)
      simp at this; omega
    · have := (eval_not hc).symm.trans (condAt hL.conds hx)
      simp at this; omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · have := q1.symm.trans (cond1 hL.conds)
    simp at this; omega
  · obtain ⟨k1, c1, d1, a1, di1, hc1, w0, w24⟩ := com (by simp)
    have hor : t ||| M.held < 2 ^ 64 := Nat.or_lt_two_pow ht64 hh64
    have := (((e14.or eh).shr hor (m := 32) (by decide)).eq (.lit 0) (by omega) (by decide)).symm.trans (cond1 hL.conds)
    have hlt : t ||| M.held < 2 ^ 32 := by simp at this; omega
    have t32 : t < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.left_le_or hlt
    have h32 : M.held < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.right_le_or hlt
    have ax : reg s1.data .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 t) := (hL.reg gx1).trans (by show UnOp.apply .trunc .W32 (reg s0.data .r14) = _; rw [h.r14])
    obtain ⟨e1, e2⟩ := Skip.div32_eq t32 h32
    refine div_step (.inl rfl) (i := 112) (by
      have := B.code.1.slice' 112 1 (by decide +kernel)
      rwa [show Pool.slice code 112 1 = [divDir .W32 .rsi] by decide +kernel] at this) (hL.at' rfl (G _ (by simp)).1 h0.df h0.live hc1 ok32) d1 (fun e ↦ ?_) (by rw [ax, a1]; exact e1) (by rw [ax, a1]; exact e2)
      fun s2 h2 k2 a2 b2 c2 ↦ ?_
    · rw [a1] at e
      have := congrArg BitVec.toNat e
      rw [low_ofNat (w := .W32) h32] at this
      simp at this; omega
    · refine rnd s2 wR32 (fun lf hlf ↦ ?_) (fun lf hlf ↦ ?_) h2 (fun g x y ↦ ?_) ((k2 .rcx (by decide) rfl).trans c1) b2 a2 ((k2 .rdi (by decide) rfl).trans di1) (hc1.join c2.nil)
        ((hg.w c2 (by decide) (by decide) fun _ h ↦ (nomatch h)).trans w0) ((hg.w c2 (by decide) (by decide) fun _ h ↦ (nomatch h)).trans w24)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
        rcases hlf with rfl | rfl <;> exact ⟨_, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
        rcases hlf with rfl | rfl
        · exact .inr ⟨(), .inr ⟨List.mem_cons_self, rfl⟩⟩
        · exact .inl ⟨by simp, rfl⟩
      · have y0 := y
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at y
        exact (k2 g x (by simp [y.1, y.2.2.1])).trans (k1 g x y0)
  · obtain ⟨k1, c1, d1, a1, di1, hc1, w0, w24⟩ := com (by simp)
    have ax : reg s1.data .rax = BitVec.ofNat 64 t := (hL.reg gx2).trans h.r14
    obtain ⟨e1, e2⟩ := Skip.div64_eq ht64 hh64
    refine div_step (.inr rfl) (i := 104) (by
      have := B.code.1.slice' 104 1 (by decide +kernel)
      rwa [show Pool.slice code 104 1 = [divDir .W64 .rsi] by decide +kernel] at this) (hL.at' rfl (G _ (by simp)).1 h0.df h0.live hc1 ok32) d1 (fun e ↦ ?_) (by rw [ax, a1]; exact e1) (by rw [ax, a1]; exact e2)
      fun s2 h2 k2 a2 b2 c2 ↦ ?_
    · rw [a1] at e
      have := congrArg BitVec.toNat e
      rw [low_ofNat (w := .W64) hh64] at this
      simp at this; omega
    · refine rnd s2 wR64 (fun lf hlf ↦ ?_) (fun lf hlf ↦ ?_) h2 (fun g x y ↦ ?_) ((k2 .rcx (by decide) rfl).trans c1) b2 a2 ((k2 .rdi (by decide) rfl).trans di1) (hc1.join c2.nil)
        ((hg.w c2 (by decide) (by decide) fun _ h ↦ (nomatch h)).trans w0) ((hg.w c2 (by decide) (by decide) fun _ h ↦ (nomatch h)).trans w24)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
        rcases hlf with rfl | rfl <;> exact ⟨_, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
        rcases hlf with rfl | rfl
        · exact .inl ⟨by simp, rfl⟩
        · exact .inr ⟨(), .inl List.mem_cons_self⟩
      · have y0 := y
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at y
        exact (k2 g x (by simp [y.1, y.2.2.1])).trans (k1 g x y0)

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
