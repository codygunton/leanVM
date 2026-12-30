module

public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Enter
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SlotSlicesClosure0Closure1
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Bits
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Run
public meta import ProverX64V3Clmul.KeccakGkr.SlotSlices.Enter
import ProverAsm.Commit.X64.Absorb.Div
import ProverAsm.Heavy

/-!
# `slot_slices`' task: the whole body

`task_ok`: with the environment `v` (`TaskEnv.Ok`), task `t` adds `v.delta t` to its worker's vector (`TaskOk`), or the run stops. Its steps:
`task_div` (48 to 72), `task_slice` (72 to 105), `task_cols` (105 to 169), `task_zero` (169 to 190), `task_fold` (190 to 437), `task_acc`
(437 to 454) and the products (`mul_loop`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1

@[expose] public section

def s48 : SState := initRo [1, 2, 3] [5384, 8, 48, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 40 8, 1, 0), (.load 1 0 8, 2, 0), (.load 2 0 8, 3, 0)]
def s72 : SState := initRo [1, 2, 3] [5384, 48, 8, 8] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0)] [("memset@GOTPCREL", 3)] [] [(.load 1 24 8, 2, 0)]
def rodL (i : Nat) : List Nat := (rodMasks.getD i ("", [])).2
def s93 : SState :=
  { initRo [1, 2, 3, 4, 5, 6, 7] [5384, 32, 32, 32, 32, 32, 32, 32] [(.rsp, .ptr 0 8)]
      [(".LCPI256_6", 1), (".LCPI256_5", 2), (".LCPI256_4", 3), (".LCPI256_3", 4), (".LCPI256_2", 5), (".LCPI256_1", 6), (".LCPI256_0", 7)]
      ((List.range 7).map fun i ↦ alignFact (i + 1) 32) with
    known := (List.range 4).map (fun j ↦ ⟨0, 56 + 8 * j, 8, .lit 225176545447116⟩) ++ (List.range 4).map (fun j ↦ ⟨0, 88 + 8 * j, 8, .lit 47851476196393130⟩) ++
      (List.range 28).map fun u ↦ ⟨u / 4 + 1, 8 * (u % 4), 8, .lit ((rodL (u / 4)).getD (u % 4) 0)⟩ }
def s174 : SState := initRo [1, 2, 3] [5384, 48, 56, 8] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0)] [("memset@GOTPCREL", 3)] [] [(.load 1 32 8, 2, 0)]
def s186 : SState := { initRo [1] [5384, 1] [(.rsp, .ptr 0 8)] [(".LCPI256_12", 1)] with known := [⟨1, 0, 1, .lit 15⟩] }
def s447 : SState := initRo [1] [5384, 48] [(.rsp, .ptr 0 8), (.r13, .ptr 0 1184), (.rbp, .ptr 1 0)]

end

sym_walk w48 := run code jt [61, 69, 590] 48 s48
sym_walk w62 := run code jt [72] 62 frS
sym_walk w70 := run code jt [72] 70 frS
sym_walk w72 := run code jt [560, 566] 72 s72
sym_walk w93 := run code jt [105] 93 s93
sym_walk x560 := run code jt [] 560 frS
sym_walk x566 := run code jt [] 566 frS
sym_walk x590 := run code jt [] 590 frS

theorem code61 : ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code[61]? = some (divDir .W64 .rcx) := by decide +kernel
theorem code69 : ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code[69]? = some (divDir .W32 .rcx) := by decide +kernel

public section

variable [Host] {k : Nat} {x : Ctx} {bs : List (BitVec 64 × Nat)}

/-- The registers that hold the task's chunk and slot. -/
@[expose] def Ix (v : TaskEnv) (t : Nat) (st : MachineState) : Prop :=
  reg st.data .rbx = BitVec.ofNat 64 (t / v.cnt) ∧ reg st.data .r12 = BitVec.ofNat 64 (t % v.cnt)

omit [Host] in
theorem Ix.next {v : TaskEnv} {t : Nat} {st st' : MachineState} (h : Ix v t st) {L : List Reg64} {Z : BitVec 64 → Prop} (hs : Stp L Z st st')
    (hL : (L.contains .rbx || L.contains .r12) = false) : Ix v t st' := by
  simp only [Bool.or_eq_false_iff] at hL
  exact ⟨(hs.regs _ hL.1).trans h.1, (hs.regs _ hL.2).trans h.2⟩

/-- A step of the body is a run of the claim's. -/
theorem Stp.ran (hx : x.Ok) {L : List Reg64} {Z : BitVec 64 → Prop} {st st' : MachineState} (h : Stp L Z st st') (hZ : ∀ q, Z q → BZ x q) :
    x.Ran bs st.data.dmem st'.data.dmem :=
  ⟨h.same.mono fun q hq ↦ .inr (.inl ((hZ q hq).elim (fun ⟨i, hi, e⟩ ↦ e ▸ hx.fr_stk (hx.fr_at (by omega)).2) And.left)), h.kept⟩

/-- A failed check of the body. -/
theorem Core.panic (hx : x.Ok) (hp : Placed code k) {p : BitVec 64} {a : Nat → UInt8} {tt i j r : Nat} {st st' : MachineState} (h : Core x k p a tt i st)
    {L : List Reg64} (hs : Stp L (BZ x) st st') (hL : L.contains .rsp = false) (hpc : st'.pc = Host.addrOf (k + j))
    {cs : List (SBool × Bool)} {S : SState} {l : Label} (hw : run code jt [] j frS = some [⟨cs, S, .call l r⟩]) (hl : l ∈ stopEntries) {Q : MachineState → Prop} :
    Eventually (x.tr bs) (fun st1 ↦ x.stp st1 ∨ Q st1) st' :=
  Eventually.monoR (hx.panic hp hw hl hpc ((hs.regs .rsp hL).trans h.rsp) fun i hi ↦ hs.kept _ (h.mem.fr i hi)) fun _ h ↦ .inl h

theorem frW (hx : x.Ok) {d : DataMem} (h : Mem x d) : WinOk x bs d (x.B, 5384) :=
  ⟨h.fr, hx.fr_nw, fun _ hi ↦ .inr (.inr (.inl (hx.fr_stk (hx.fr_at hi).2)))⟩

theorem frWr (hx : x.Ok) : ∀ i < 5384, x.wr bs (x.B + BitVec.ofNat 64 i) := fun _ hi ↦ .inr (.inl (hx.fr_stk (hx.fr_at hi).2))

/-- A window inside the frame is the frame's. -/
theorem fr_sub (hx : x.Ok) {o n : Nat} (ho : o + n ≤ 5384) {q : BitVec 64} (h : InRange (x.B + BitVec.ofNat 64 o) n q) : InRange x.B 5384 q := by
  have hB := hx.fr_nw
  unfold NoWrap at hB
  by_cases hn : n = 0
  · subst hn; unfold InRange at h; omega
  have hnw : NoWrap (x.B + BitVec.ofNat 64 o) n := by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff hnw).1 h).1 ((Sym.inRange_iff hnw).1 h).2
  rw [add_off]; exact (hx.fr_at (by omega)).2

section
variable {v : TaskEnv} (hv : v.Ok x.cenv x.R x.m0.dmem) {d : DataMem} (hm : Mem x d)
include hv hm

theorem TaskEnv.Ok.win {r : BitVec 64 × Nat} (hr : r ∈ v.objs x.cenv) : WinOk x bs d r := by
  obtain ⟨h1, h2, h3⟩ := hv.obj r hr
  exact ⟨fun i hi ↦ by rw [hm.fix _ (.inl (h3 i hi))]; exact h1 i hi, h2, fun i hi ↦ .inl (h3 i hi)⟩

theorem TaskEnv.Ok.reg (hx : x.Ok) {r : BitVec 64 × Nat} (hr : r ∈ v.objs x.cenv) (hn : 0 < r.2) : RegOk x bs d r := by
  obtain ⟨h1, h2, h3⟩ := hv.obj r hr
  exact hx.roR hm.fix hn h1 h2 fun i hi ↦ .inl (h3 i hi)

theorem TaskEnv.Ok.word {a : BitVec 64} {o w n : Nat} (hp : (a, o, w) ∈ v.ws x.cenv) (hr : (a, n) ∈ v.objs x.cenv) (ho : o + 8 ≤ n) :
    WordAt d (a + BitVec.ofNat 64 o) 8 w := (hv.words _ hp).1.of_agree fun i hi ↦ hm.fix _ (.inl (by
  rw [add_off]; exact (hv.obj _ hr).2.2 _ (by show o + i < n; omega)))

end

/-- **The task's slot and chunk.** -/
theorem task_div (hx : x.Ok) (hp : Placed code k) {v : TaskEnv} (hv : v.Ok x.cenv x.R x.m0.dmem) {p : BitVec 64} (hb : Blk x p bs) {t : Nat} (ht : t < 2 ^ 64)
    {a : Nat → UInt8} {st : MachineState} (h : AtLoop x k 48 p t a st) :
    Seg x bs (fun st1 ↦ Core x k p a t 72 st1 ∧ Ix v t st1 ∧ 0 < v.cnt) st := by
  have hcnt : v.cnt < 2 ^ 64 := (hv.words (v.qc, 0, v.cnt) (by simp [TaskEnv.ws])).2
  have hr : Regs x bs st.data.dmem [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] :=
    .of_ro h.mem.fr (by simpa using ⟨hx.objR h.mem.fix (r := (x.c2, 8)) (by simp [Ctx.objs]), hv.reg h.mem hx (r := (x.cenv, 48)) (by simp [TaskEnv.objs]) (Nat.succ_pos _),
      hv.reg h.mem hx (r := (v.qc, 8)) (by simp [TaskEnv.objs]) (Nat.succ_pos _)⟩) rfl
  have L1 : (Sym.load 0 40 8).eval (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0) = x.c2 := ldW rfl h.c2
  have L2 : (Sym.load 1 0 8).eval (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0) = x.cenv :=
    ldW rfl (hx.envW h.mem.fix (p := (x.c2, 0, x.cenv.toNat)) (by simp [Ctx.ws]) (x.c2, 8) (by simp [Ctx.objs]) rfl (Nat.le_refl _))
  have L3 : (Sym.load 2 0 8).eval (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0) = v.qc :=
    ldW rfl (hv.word h.mem (a := x.cenv) (w := v.qc.toNat) (n := 48) (by simp [TaskEnv.ws]) (by simp [TaskEnv.objs]) (by decide))
  have L4 : (Sym.load 3 0 8).eval (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0) = BitVec.ofNat 64 v.cnt :=
    ld rfl (hv.word h.mem (a := v.qc) (w := v.cnt) (n := 8) (by simp [TaskEnv.ws]) (by simp [TaskEnv.objs]) (by decide))
  have hm : Match (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0) s48 st.data := by
    have b1 : (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0).base 1 = x.c2 := rfl
    have b2 : (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0).base 2 = x.cenv := rfl
    have b3 : (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0).base 3 = v.qc := rfl
    have a1 := L1.trans (b1.symm.trans (ptr0 _).symm)
    have a2 := L2.trans (b2.symm.trans (ptr0 _).symm)
    have a3 := L3.trans (b3.symm.trans (ptr0 _).symm)
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨frame_known h.rsp, trivial⟩ trivial trivial ⟨a1, a2, a3, trivial⟩
  -- The state after the walk, RBP the task's environment.
  have core : ∀ {S : SState} {st1 : MachineState} {i : Nat}, Match (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0) S st1.data →
      keepsR S [.rsp, .rax, .rcx, .rdx, .rbp] = true → writesWithin S [] = true → S.reg .rsp = some (.ptr 0 8) → S.reg .rbp = some (.load 1 0 8) →
      st1.pc = Host.addrOf (k + i) → Stp [.rax, .rcx, .rdx, .rbp] (BZ x) st st1 ∧ Core x k p a t i st1 := fun {S st1 i} h1 hK hW hs hbp hpc ↦ by
    have s1 := (hr.stp hx h1 hK (lim := []) hW rfl).fix_rsp ((h1.regs .rsp _ hs).trans h.rsp.symm)
    have s2 : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ hr.same hx h1 hW fun _ h ↦ absurd h List.not_mem_nil
    have w : ∀ {b : BitVec 64} {n w : Nat}, WordAt st.data.dmem b n w → WordAt st1.data.dmem b n w := fun hw ↦ hw.of_agree fun i _ ↦ s2 _
    exact ⟨s1, ⟨⟨hpc, (h1.regs .rsp _ hs).trans rfl, s1.df.trans h.df, h.mem.step hx s1.kept (Z := fun _ ↦ False) (fun q _ ↦ s2 q) fun _ h ↦ h.elim⟩,
      (s1.regs .r14 rfl).trans h.r14, (s1.regs .r15 rfl).trans h.r15, (h1.regs .rbp _ hbp).trans L2, w h.slots, w h.ptr, w h.c2,
      fun q hq j hj ↦ w (h.mask q hq j hj), h.slot.agree (fun q _ ↦ s2 q) fun i _ ↦ s2 _⟩⟩
  have hcx : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 3 0 8) (.load 3 0 8)) (.lit 0)).eval (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0) = b →
      b = false → 0 < v.cnt := fun b hb hf ↦ Nat.pos_of_ne_zero fun h0 ↦ by
    subst hf
    rw [h0] at L4
    simp [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply] at hb
    exact hb L4
  -- A division, then the moves to RBX and R12.
  have dv : ∀ {w : Width} {i : Nat} {st1 : MachineState}, (w = .W32 ∨ w = .W64) → ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1.code[i]? = some (divDir w .rcx) →
      Core x k p a t i st1 → reg st1.data .rdx = 0 → low w (reg st1.data .rcx) ≠ 0 →
      Eventually (x.tr bs) (fun st2 ↦ Core x k p a t (i + 1) st2 ∧ x.Ran bs st1.data.dmem st2.data.dmem ∧
        reg st2.data .rax = udivW w (reg st1.data .rax) (reg st1.data .rcx) ∧ reg st2.data .rdx = umodW w (reg st1.data .rax) (reg st1.data .rcx)) st1 :=
    fun {w i st1} hw hc c1 hdx hr0 ↦ by
      obtain ⟨m1, pc1⟩ := st1
      obtain rfl := c1.pc
      let env : Env := { wenv m1 [] [] with vars := fun j ↦ if j = 0 then udivW w (reg m1 .rax) (reg m1 .rcx) else umodW w (reg m1 .rax) (reg m1 .rcx) }
      have hm1 : Match env (init []) m1 := match_ofMachine_ro (regions := []) (vars := fun j ↦ if j = 0 then udivW w (reg m1 .rax) (reg m1 .rcx) else umodW w (reg m1 .rax) (reg m1 .rcx))
        (ro := []) (sregions := []) (known := []) (labels := []) (bounds := []) (aliases := []) trivial trivial trivial trivial trivial
      have hwf : env.WFRo := ⟨fun _ _ _ h ↦ by simp [env, wenv, Env.ofMachine] at h, fun _ _ _ h ↦ by simp [env, wenv, Env.ofMachine] at h, fun _ _ _ _ _ _ _ _ h ↦ by simp [env, wenv, Env.ofMachine] at h⟩
      refine Eventually.monoR (Eventually.of_imp (fun _ _ h ↦ .inl h) ((step_divAcc (Rd := x.rd bs) (Wr := x.wr bs) hw (i := 0) (j := 1) (placed_infix hp hc) hm1
        (by show low w (reg m1 .rdx) = 0; rw [show reg m1 .rdx = 0 from hdx]; rcases hw with rfl | rfl <;> rfl) hr0 rfl rfl).toIn)) fun st2 ⟨p2, m2⟩ ↦ ?_
      have s2 : Stp [.rax, .rdx] (fun _ ↦ False) ⟨m1, Host.addrOf (k + i)⟩ st2 := ⟨fun r hr ↦ m2.regs r (.reg r) (by revert hr; cases r <;> decide), m2.df,
        fun q _ ↦ (m2.sameOutside_within hwf (lim := []) rfl) q fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil, m2.kept_ro hwf⟩
      exact ⟨c1.next hx hb s2 (by decide) (fun _ h ↦ h.elim) p2, s2.ran hx fun _ h ↦ h.elim, m2.regs .rax (.var 0) rfl, m2.regs .rdx (.var 1) rfl⟩
  refine hr.walk hx hp w48 (ret := 0) h.pc hm ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st1 ⟨h1, _, h3⟩ ↦ ?_, fun st1 ⟨h1, c1, h3⟩ ↦ ?_, fun st1 ⟨h1, c1, h3⟩ ↦ ?_, trivial⟩
  · have := (core h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h3)
    exact Eventually.monoR (hx.panic hp x590 (by simp [stopEntries]) h3 this.2.rsp this.2.mem.fr) fun _ h ↦ .inl h
  · -- The 32-bit division.
    obtain ⟨s1, c⟩ := core h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h3
    have h0 := hcx _ c1.2.1 rfl
    have hsm : t < 2 ^ 32 ∧ v.cnt < 2 ^ 32 := by
      have e := c1.1
      have e1 : (Sym.reg .r14).eval (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0) = BitVec.ofNat 64 t := h.r14
      have := ProverAsm.Commit.X64.Absorb.shr_or_eq_zero ht hcnt
      simp only [SBool.eval, Sym.eval] at e
      rw [show (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0).regs .r14 = BitVec.ofNat 64 t from h.r14,
        show (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0).load 3 0 8 = BitVec.ofNat 64 v.cnt from L4, this] at e
      exact of_decide_eq_true e
    have hax : reg st1.data .rax = BitVec.ofNat 64 t := (h1.regs .rax (.un .trunc .W32 (.reg .r14)) (by decide +kernel)).trans (by
      rw [Sym.eval, show (Sym.reg .r14).eval (x.env st.data [(x.c2, 8), (x.cenv, 48), (v.qc, 8)] [1, 2, 3] 0) = BitVec.ofNat 64 t from h.r14]
      exact ProverAsm.Commit.X64.Absorb.trunc32_apply hsm.1)
    have hcx' : reg st1.data .rcx = BitVec.ofNat 64 v.cnt := (h1.regs .rcx (.load 3 0 8) (by decide +kernel)).trans L4
    refine eventually_trans _ _ _ _ (dv (.inl rfl) code69 c (h1.regs .rdx (.lit 0) (by decide +kernel)) (by rw [hcx']; exact ProverAsm.Commit.X64.Absorb.low32_ne hsm.2 h0)) fun st2 ⟨c2, r2, a2, d2⟩ ↦ ?_
    have q := ProverAsm.Commit.X64.Absorb.div32_apply t v.cnt hsm.1 hsm.2
    rw [ProverAsm.Commit.X64.Absorb.trunc32_apply hsm.1] at q
    rw [hax, hcx'] at a2 d2
    rw [q.1] at a2
    rw [q.2] at d2
    have hf := c2.toBody.frame (bs := bs)
    refine hf.walk hx hp w70 (ret := 0) c2.pc c2.toBody.frMatch ⟨trivial, trivial⟩ ⟨fun st3 ⟨h3, _, p3⟩ ↦ .done _ (.inr ?_), trivial⟩
    have s3 := (hf.stp hx h3 (L := [.rsp, .rbx, .r12]) (by decide +kernel) (lim := []) (by decide +kernel) rfl).fix_rsp ((h3.regs .rsp (.ptr 0 8) (by decide +kernel)).trans c2.rsp.symm)
    have le1 : t / v.cnt < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hsm.1
    have le2 : t % v.cnt < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hsm.1
    refine ⟨((s1.ran hx fun _ h ↦ h).trans r2).trans (s3.ran hx fun _ h ↦ h), c2.next hx hb s3 (by decide) (fun _ h ↦ h) p3, ⟨?_, ?_⟩, h0⟩
    · refine (h3.regs .rbx (.un .trunc .W32 (.reg .rax)) (by decide +kernel)).trans ?_
      rw [Sym.eval, show (Sym.reg .rax).eval (x.env st2.data [] [] 0) = _ from a2]
      exact ProverAsm.Commit.X64.Absorb.trunc32_apply le1
    · refine (h3.regs .r12 (.un .trunc .W32 (.reg .rdx)) (by decide +kernel)).trans ?_
      rw [Sym.eval, show (Sym.reg .rdx).eval (x.env st2.data [] [] 0) = _ from d2]
      exact ProverAsm.Commit.X64.Absorb.trunc32_apply le2
  · -- The 64-bit division.
    obtain ⟨s1, c⟩ := core h1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h3
    have h0 := hcx _ c1.2.1 rfl
    have hax : reg st1.data .rax = BitVec.ofNat 64 t := (h1.regs .rax (.reg .r14) (by decide +kernel)).trans h.r14
    have hcx' : reg st1.data .rcx = BitVec.ofNat 64 v.cnt := (h1.regs .rcx (.load 3 0 8) (by decide +kernel)).trans L4
    refine eventually_trans _ _ _ _ (dv (.inr rfl) code61 c (h1.regs .rdx (.lit 0) (by decide +kernel)) (by
      rw [hcx', low_W64]; exact fun e ↦ absurd (ofNat_inj (b := 0) hcnt (by decide) e) (by omega))) fun st2 ⟨c2, r2, a2, d2⟩ ↦ ?_
    have q := ProverAsm.Commit.X64.Absorb.div64_apply t v.cnt ht hcnt
    rw [hax, hcx'] at a2 d2
    rw [q.1] at a2
    rw [q.2] at d2
    have hf := c2.toBody.frame (bs := bs)
    refine hf.walk hx hp w62 (ret := 0) c2.pc c2.toBody.frMatch ⟨trivial, trivial⟩ ⟨fun st3 ⟨h3, _, p3⟩ ↦ .done _ (.inr ?_), trivial⟩
    have s3 := (hf.stp hx h3 (L := [.rsp, .rbx, .r12]) (by decide +kernel) (lim := []) (by decide +kernel) rfl).fix_rsp ((h3.regs .rsp (.ptr 0 8) (by decide +kernel)).trans c2.rsp.symm)
    exact ⟨((s1.ran hx fun _ h ↦ h).trans r2).trans (s3.ran hx fun _ h ↦ h), c2.next hx hb s3 (by decide) (fun _ h ↦ h) p3,
      ⟨(h3.regs .rbx (.reg .rax) (by decide +kernel)).trans a2, (h3.regs .r12 (.reg .rdx) (by decide +kernel)).trans d2⟩, h0⟩

/-! ## The window, and the masks -/

/-- The base of the window, as the code computes it. -/
@[expose] def baseS : Sym := .bin .add .W64 (.bin .mul .W64 (.load 2 0 8) (.reg .r12)) (.bin .shl .W64 (.reg .rbx) (.lit 8))

omit [Host] in
theorem base_val (n r c : Nat) : BitVec.ofNat 64 n * BitVec.ofNat 64 r + BitVec.ofNat 64 c <<< 8 = BitVec.ofNat 64 ((r * n + c * 256) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mod]
  rw [Nat.mul_comm r n, Nat.add_mod (n * r), Nat.mul_mod n r, Nat.mul_mod c 256]
  simp

omit [Host] in
theorem shl3 (n : Nat) : BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

omit [Host] in
theorem align_ok [Kraken.Labels] {env : Env} {r : Nat} (h : (env.base r).toNat % 32 = 0) : ((alignFact r 32).1.eval env).toNat < (alignFact r 32).2 := by
  show ((Sym.bin .and .W64 (.ptr r 0) (.lit (32 - 1))).eval env).toNat < 1
  have e : (Sym.bin .and .W64 (.ptr r 0) (.lit (32 - 1))).eval env = env.base r &&& 31#64 := by simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [e, BitVec.toNat_and, show (31#64).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h]
  decide

/-- The state at the columns' loop. -/
structure AtCols (x : Ctx) (k : Nat) (v : TaskEnv) (p : BitVec 64) (t : Nat) (a : Nat → UInt8) (st : MachineState) : Prop where
  core : Core x k p a (t + 1) 105 st
  ix : Ix v t st
  r13 : reg st.data .r13 = v.cp + BitVec.ofNat 64 (8 * v.base t)
  le : v.base t + 256 ≤ v.cl
  rdx : reg st.data .rdx = 0
  rax : reg st.data .rax = 0
  lits : ∀ q ∈ colMasks, VLit st.data q.1 q.2

/-- **The bounds of the task's window**, its columns cleared, and the masks loaded. -/
theorem task_slice (hx : x.Ok) (hp : Placed code k) {v : TaskEnv} (hv : v.Ok x.cenv x.R x.m0.dmem) {p : BitVec 64} (hb : Blk x p bs) {t : Nat} {a : Nat → UInt8}
    {st : MachineState} (h : Core x k p a t 72 st) (hi : Ix v t st) : Seg x bs (AtCols x k v p t a) st := by
  have hcl : v.cl < 2 ^ 64 := (hv.words (x.cenv, 16, v.cl) (by simp [TaskEnv.ws])).2
  have hbs : v.base t < 2 ^ 64 := Nat.mod_lt _ (by decide)
  obtain ⟨g1, g2⟩ := hx.gotR h.mem.fix (bs := bs) (l := "memset") (by decide) (by decide)
  have hl : gotLabel "memset" = "memset@GOTPCREL" := by decide
  have hr : Regs x bs st.data.dmem [(x.cenv, 48), (v.qn, 8), (gotAddr "memset", 8)] [1, 2, 3] :=
    .of_ro h.mem.fr (by simpa using ⟨hv.reg h.mem hx (r := (x.cenv, 48)) (by simp [TaskEnv.objs]) (Nat.succ_pos _),
      hv.reg h.mem hx (r := (v.qn, 8)) (by simp [TaskEnv.objs]) (Nat.succ_pos _), g1⟩) rfl
  generalize hE : x.env st.data [(x.cenv, 48), (v.qn, 8), (gotAddr "memset", 8)] [1, 2, 3] (Host.addrOf (k + 93)).toBitVec = E
  have L1 : (Sym.load 1 24 8).eval E = v.qn := by
    subst hE; exact ldW rfl (hv.word h.mem (a := x.cenv) (w := v.qn.toNat) (n := 48) (by simp [TaskEnv.ws]) (by simp [TaskEnv.objs]) (by decide))
  have L2 : (Sym.load 1 16 8).eval E = BitVec.ofNat 64 v.cl := by
    subst hE; exact ld rfl (hv.word h.mem (a := x.cenv) (w := v.cl) (n := 48) (by simp [TaskEnv.ws]) (by simp [TaskEnv.objs]) (by decide))
  have L3 : (Sym.load 1 8 8).eval E = v.cp := by
    subst hE; exact ldW rfl (hv.word h.mem (a := x.cenv) (w := v.cp.toNat) (n := 48) (by simp [TaskEnv.ws]) (by simp [TaskEnv.objs]) (by decide))
  have L4 : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 v.n := by
    subst hE; exact ld rfl (hv.word h.mem (a := v.qn) (w := v.n) (n := 8) (by simp [TaskEnv.ws]) (by simp [TaskEnv.objs]) (by decide))
  have L5 : (Sym.load 3 0 8).eval E = (Kraken.label! "memset").toBitVec := by subst hE; exact ldW rfl (at0 g2)
  have Lb : baseS.eval E = BitVec.ofNat 64 (v.base t) := by
    have l1 : E.load 2 0 8 = BitVec.ofNat 64 v.n := L4
    have l2 : E.regs .r12 = BitVec.ofNat 64 (t % v.cnt) := by subst hE; exact hi.2
    have l3 : E.regs .rbx = BitVec.ofNat 64 (t / v.cnt) := by subst hE; exact hi.1
    simp only [baseS, Sym.eval, BinOp.apply, low_W64, ext_W64, l1, l2, l3, shiftCount_lit .W64 8 (by decide)]
    exact base_val _ _ _
  have hm : Match E s72 st.data := by
    have b2 : E.base 2 = v.qn := by subst hE; rfl
    have a1 := L1.trans (b2.symm.trans (ptr0 _).symm)
    subst hE
    have b1 : (x.env st.data [(x.cenv, 48), (v.qn, 8), (gotAddr "memset", 8)] [1, 2, 3] (Host.addrOf (k + 93)).toBitVec).base 1 = x.cenv := rfl
    have k1 : st.data.regs.get64 .rbp = (Sym.ptr 1 0).eval (x.env st.data [(x.cenv, 48), (v.qn, 8), (gotAddr "memset", 8)] [1, 2, 3] (Host.addrOf (k + 93)).toBitVec) := by
      simp only [Sym.eval, b1, ptr0]; exact h.rbp
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨frame_known h.rsp, k1, trivial⟩ ⟨by rw [← hl]; rfl, trivial⟩ trivial ⟨a1, trivial⟩
  have pan : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → keepsR S [.rsp, .rax, .rcx, .rdx, .rbp, .r13] = true → writesWithin S [] = true →
      S.reg .rsp = some (.ptr 0 8) → Stp [.rax, .rcx, .rdx, .rbp, .r13] (BZ x) st st1 := fun {S st1} h1 hK hW hs ↦ by
    subst hE
    exact (hr.stp hx h1 hK (lim := []) hW rfl).fix_rsp ((h1.regs .rsp _ hs).trans h.rsp.symm)
  refine hr.walk hx hp w72 (ret := (Host.addrOf (k + 93)).toBitVec) h.pc (hE ▸ hm) ⟨trivial, trivial, rfl, trivial⟩ ?_
  rw [hE]
  refine ⟨fun st1 ⟨h1, _, h3⟩ ↦ h.panic hx hp (pan h1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl h3 x560 (by simp [stopEntries]),
    fun st1 ⟨h1, _, h3⟩ ↦ h.panic hx hp (pan h1 (by decide +kernel) (by decide +kernel) (by decide +kernel)) rfl h3 x566 (by simp [stopEntries]),
    fun st1 ⟨h1, c1, h3⟩ ↦ ?_, trivial⟩
  -- The window is inside the block.
  have le : v.base t + 256 ≤ v.cl := by
    have e1 := c1.1
    have e2 := c1.2.1
    have eS : (Sym.bin .sub .W64 (.load 1 16 8) baseS).eval E = BitVec.ofNat 64 v.cl - BitVec.ofNat 64 (v.base t) := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at L2 Lb ⊢
      rw [L2, Lb]
    have e2' : BitVec.ult (BitVec.ofNat 64 v.cl) (BitVec.ofNat 64 (v.base t)) = false := by
      have : (SBool.cmp .ult .W64 (.load 1 16 8) baseS).eval E = false := e2
      simpa only [SBool.eval, CmpOp.apply, low_W64, L2, Lb] using this
    have e1' : ((BitVec.ofNat 64 v.cl - BitVec.ofNat 64 (v.base t)).ult (BitVec.ofNat 64 255) || (BitVec.ofNat 64 v.cl - BitVec.ofNat 64 (v.base t)) == BitVec.ofNat 64 255) = false := by
      have : (SBool.or (.cmp .ult .W64 (.bin .sub .W64 (.load 1 16 8) baseS) (.lit 255)) (.cmp .eq .W64 (.bin .sub .W64 (.load 1 16 8) baseS) (.lit 255))).eval E = false := e1
      have l : (Sym.lit 255).eval E = BitVec.ofNat 64 255 := rfl
      simpa only [SBool.eval, CmpOp.apply, low_W64, eS, l] using this
    rw [BitVec.ult_eq_decide, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl, Nat.mod_eq_of_lt hbs] at e2'
    simp only [Bool.or_eq_false_iff, BitVec.ult_eq_decide, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at e1'
    have es : (BitVec.ofNat 64 v.cl - BitVec.ofNat 64 (v.base t)).toNat = v.cl - v.base t := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    obtain ⟨u1, u2⟩ := e1'
    rw [es] at u1
    have : v.cl - v.base t ≠ 255 := fun e ↦ u2 (BitVec.eq_of_toNat_eq (by rw [es, e]; rfl))
    have : ¬ v.cl - v.base t < 255 := u1
    omega
  have r13 : reg st1.data .r13 = v.cp + BitVec.ofNat 64 (8 * v.base t) := (h1.regs .r13 (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 baseS (.lit 3))) (by decide +kernel)).trans (by
    have e1 : ∀ c d : Sym, (Sym.bin .add .W64 c d).eval E = c.eval E + d.eval E := fun _ _ ↦ by simp [Sym.eval, BinOp.apply, low_W64, ext_W64]
    have e2 : ∀ c : Sym, (Sym.bin .shl .W64 c (.lit 3)).eval E = c.eval E <<< 3 := fun _ ↦ by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 3 (by decide)]
    rw [e1, e2, L3, Lb, shl3])
  have r14 : reg st1.data .r14 = BitVec.ofNat 64 (t + 1) := (h1.regs .r14 (.bin .add .W64 (.reg .r14) (.lit 1)) (by decide +kernel)).trans (by
    have l : E.regs .r14 = BitVec.ofNat 64 t := by subst hE; exact h.r14
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, l, cnt_eq rfl])
  have rbp1 : reg st1.data .rbp = reg st.data .rbp := by
    subst hE
    exact ((h1.regs .rbp (.ptr 1 0) (by decide +kernel)).trans (ptr0 _)).trans h.rbp.symm
  have s1' : Stp [.rsp, .rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r13, .r14] (BZ x) st st1 := by
    subst hE; exact hr.stp hx h1 (by decide +kernel) (lim := [(0, 0, 8)]) (by decide +kernel) rfl
  have s1 : Stp [.rsp, .rax, .rcx, .rdx, .rsi, .rdi, .r13, .r14] (BZ x) st st1 := ⟨fun r hr ↦ by
    by_cases e : r = .rbp
    · rw [e, rbp1]
    · exact s1'.regs r (by revert hr e; cases r <;> decide), s1'.df, s1'.same, s1'.kept⟩
  have hdf := h1.df
  have rsp1 : rspOf st1.data = x.B := by subst hE; exact (h1.regs .rsp (.ptr 0 0) (by decide +kernel)).trans (ptr0 _)
  have hrdi : reg st1.data .rdi = x.B + BitVec.ofNat 64 3280 := by subst hE; exact h1.regs .rdi (.ptr 0 3280) (by decide +kernel)
  refine set_call hx (o := 3280) (n := 2048) (i' := 93) h.mem s1 (M := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14]) (by intro r; cases r <;> decide)
    (by decide) (by decide) (by decide) h.rsp h.df (h3.1.trans ((congrArg Int64.ofBitVec L5).trans (Int64.ofBitVec_toBitVec _))) h3.2 rsp1 hrdi (h1.regs .rsi (.lit 0) (by decide +kernel))
    (h1.regs .rdx (.lit 2048) (by decide +kernel)) fun st2 p2 s2 _ s2b ↦ ?_
  have rsp2 : reg st2.data .rsp = x.B + 8#64 := (s2.regs .rsp rfl).trans h.rsp
  have m2 : Mem x st2.data.dmem := h.mem.step hx s2.kept s2.same fun q hq ↦ by
    rcases hq.elim id (LZ.bz hx (by decide) (by decide)) with ⟨j, hj, rfl⟩ | ⟨h1, h2⟩
    · exact .inl ⟨j, by omega, by omega, rfl⟩
    · exact .inr ⟨h2, fun hf ↦ (hx.fix q hf).1 h1⟩
  have mask2 : ∀ q ∈ masks, ∀ j < 4, WordAt st2.data.dmem (x.B + BitVec.ofNat 64 (q.1 + 8 * j)) 8 q.2 := fun q hq j hj ↦ (h.mask q hq j hj).of_agree fun i hi ↦ by
    have hq' : 56 ≤ q.1 ∧ q.1 ≤ 120 := by revert q; decide
    rw [add_off]
    refine s2.same _ fun hZ ↦ ?_
    rcases hZ.elim id (LZ.bz hx (by decide) (by decide)) with ⟨j', hj', e⟩ | ⟨-, h2⟩
    · have e1 := (hx.fr_at (i := q.1 + 8 * j + i) (by omega)).1
      rw [e, (hx.fr_at (i := j') (by omega)).1] at e1
      omega
    · exact h2 (hx.fr_at (by omega)).2
  -- The masks.
  have rl : ∀ i < 7, (rodMasks.getD i ("", [])) ∈ rodMasks := by decide
  have rlt : ∀ i < 7, ∀ j < 4, (rodL i).getD j 0 < 2 ^ 64 := by decide
  let ad : Nat → BitVec 64 := fun i ↦ addrOf (rodMasks.getD i ("", [])).1
  have reg32 : ∀ i < 7, RegOk x bs st2.data.dmem (ad i, 32) := fun i hi ↦ by
    obtain ⟨m1, n1, r1, -⟩ := hv.masks _ (rl i hi)
    refine hx.roR m2.fix (Nat.succ_pos _) (fun u hu ↦ ?_) n1 fun u hu ↦ .inl (r1 u hu)
    have := (m1 (u / 8) (by omega)).1 (u % 8) (Nat.mod_lt _ (by decide))
    rwa [add_off, show 8 * (u / 8) + u % 8 = u by omega] at this
  have hr2 : Regs x bs st2.data.dmem [(ad 0, 32), (ad 1, 32), (ad 2, 32), (ad 3, 32), (ad 4, 32), (ad 5, 32), (ad 6, 32)] [1, 2, 3, 4, 5, 6, 7] :=
    .of_ro m2.fr (by simpa using ⟨reg32 0 (by decide), reg32 1 (by decide), reg32 2 (by decide), reg32 3 (by decide), reg32 4 (by decide), reg32 5 (by decide), reg32 6 (by decide)⟩) rfl
  have kn : ∀ {b : BitVec 64} {o w : Nat}, w < 2 ^ 64 → WordAt st2.data.dmem (b + BitVec.ofNat 64 o) 8 w → ∀ i < 8,
      st2.data.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 w) i) := fun _ hw i hi ↦ by
    have := Sym.get?_of_word hw.1 hi
    rwa [add_off, ProverAsm.Runtime.word_of_wordAt hw] at this
  have hm2 : Match (x.env st2.data [(ad 0, 32), (ad 1, 32), (ad 2, 32), (ad 3, 32), (ad 4, 32), (ad 5, 32), (ad 6, 32)] [1, 2, 3, 4, 5, 6, 7] 0) s93 st2.data := by
    have al : ∀ i < 7, (ad i).toNat % 32 = 0 := fun i hi ↦ (hv.masks _ (rl i hi)).2.2.2
    have bnd : AllOf (fun p ↦ (p.1.eval (x.env st2.data [(ad 0, 32), (ad 1, 32), (ad 2, 32), (ad 3, 32), (ad 4, 32), (ad 5, 32), (ad 6, 32)] [1, 2, 3, 4, 5, 6, 7] 0)).toNat < p.2)
        ((List.range 7).map fun i ↦ alignFact (i + 1) 32) :=
      ⟨align_ok (r := 1) (al 0 (by decide)), align_ok (r := 2) (al 1 (by decide)), align_ok (r := 3) (al 2 (by decide)), align_ok (r := 4) (al 3 (by decide)),
        align_ok (r := 5) (al 4 (by decide)), align_ok (r := 6) (al 5 (by decide)), align_ok (r := 7) (al 6 (by decide)), trivial⟩
    have m0 : Match (x.env st2.data [(ad 0, 32), (ad 1, 32), (ad 2, 32), (ad 3, 32), (ad 4, 32), (ad 5, 32), (ad 6, 32)] [1, 2, 3, 4, 5, 6, 7] 0)
        (initRo [1, 2, 3, 4, 5, 6, 7] [5384, 32, 32, 32, 32, 32, 32, 32] [(.rsp, .ptr 0 8)]
          [(".LCPI256_6", 1), (".LCPI256_5", 2), (".LCPI256_4", 3), (".LCPI256_3", 4), (".LCPI256_2", 5), (".LCPI256_1", 6), (".LCPI256_0", 7)]
          ((List.range 7).map fun i ↦ alignFact (i + 1) 32)) st2.data :=
      match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨frame_known rsp2, trivial⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ bnd trivial
    refine { m0 with known := fun w hw i hi ↦ ?_ }
    simp only [s93, List.mem_append, List.mem_map, List.mem_range] at hw
    rcases hw with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨u, hu, rfl⟩
    · exact kn (by decide) (mask2 (56, 225176545447116) (by simp [masks]) j hj) i hi
    · exact kn (by decide) (mask2 (88, 47851476196393130) (by simp [masks]) j hj) i hi
    · have hu7 : u / 4 < 7 := by omega
      have hw := ((hv.masks _ (rl (u / 4) hu7)).1 (u % 4) (Nat.mod_lt _ (by decide)))
      have hw' : WordAt st2.data.dmem (ad (u / 4) + BitVec.ofNat 64 (8 * (u % 4))) 8 ((rodL (u / 4)).getD (u % 4) 0) := hw.of_agree fun i hi ↦ by
        rw [add_off]; exact m2.fix _ (.inl ((hv.masks _ (rl (u / 4) hu7)).2.2.1 _ (by omega)))
      have hb : ∀ i < 7, (x.env st2.data [(ad 0, 32), (ad 1, 32), (ad 2, 32), (ad 3, 32), (ad 4, 32), (ad 5, 32), (ad 6, 32)] [1, 2, 3, 4, 5, 6, 7] 0).base (i + 1) = ad i := by
        intro i hi
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | 3, _ => rfl
        | 4, _ => rfl
        | 5, _ => rfl
        | 6, _ => rfl
      show st2.data.dmem.get? (Env.base _ (u / 4 + 1) + _) = _
      rw [hb _ hu7]
      exact kn (rlt _ hu7 _ (Nat.mod_lt _ (by decide))) hw' i hi
  refine hr2.walk hx hp w93 (ret := 0) p2 hm2 ⟨trivial, trivial⟩ ⟨fun st3 ⟨h4, _, p3⟩ ↦ .done _ (.inr ?_), trivial⟩
  have s3 := (hr2.stp hx h4 (L := [.rsp, .rax, .rdx]) (by decide +kernel) (lim := []) (by decide +kernel) rfl).fix_rsp ((h4.regs .rsp (.ptr 0 8) (by decide +kernel)).trans rsp2.symm)
  have s4 : Stp [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] (BZ x) st st3 := s2.trans s3 (by regs_sub) fun q hq ↦
    hq.elim (fun hq ↦ hq.elim id (LZ.bz hx (by decide) (by decide))) id
  have r14' : reg st3.data .r14 = BitVec.ofNat 64 (t + 1) := (s3.regs .r14 rfl).trans ((s2b .r14 rfl).trans r14)
  have r13' : reg st3.data .r13 = v.cp + BitVec.ofNat 64 (8 * v.base t) := (s3.regs .r13 rfl).trans ((s2b .r13 rfl).trans r13)
  exact ⟨s4.ran hx fun _ h ↦ h, h.next14 hx hb s4 (by decide) (fun _ h ↦ h) p3 r14', hi.next s4 rfl, r13', le, h4.regs .rdx (.lit 0) (by decide +kernel),
    h4.regs .rax (.lit 0) (by decide +kernel), fun q hq ↦ .of h4 (by revert q; decide +kernel)⟩

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
