import ProverX64V3Clmul.Runtime.Threads.Pool.Off

/-!
# A parked worker's futex cycle, at the state level (threads, the examples)

The examples with two threads need a run in which a worker stays parked for ever: asleep on its parker's word, it
wakes for no reason (`Step.spurious`), the futex returns `0` (`Step.resume`), and its loop goes back to the wait by
174, 152, 153, the failed `lock cmpxchgl` at 154 (the word `PARKED`, not `NOTIFIED`), 155, 157, the word's load at
160, 161 .. 173 and the futex call, where it sleeps again (`Step.sleep`: the word holds `PARKED`). This file gives
the pieces of that cycle, each from the landed walks (`Pool/Park.lean`) with the branch each takes:

- `loopOff`: a directive of the workers' loop with bytes is no place of the library, from `TextOk` (the loop has
  no data directive);
- `wsegT`: a walk of the loop's frame is a run within `RW`, by `loopOff`;
- `prun174z`, `prun155n`, `prun161p`: the walks from 174 with RAX `0`, from 155 with ZF clear and from 161 with EAX
  `PARKED`, each to its one leaf;
- `cas154f`, `load160v`: the `lock cmpxchgl` at 154 that fails on `PARKED` (ZF clear, memory kept) and the load at
  160, each a step within equality.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Pool

/-! ## The loop off the library -/

/-- Directive `d` is data (`IsData`). -/
def isDataB : Directive → Bool
  | .byteArray _ | .word _ _ => true
  | _ => false

theorem loop_noData : Closure0Closure1Closure12.code.all (fun d ↦ !isDataB d) = true := by decide +kernel

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A directive of the workers' loop with bytes is no place of the library** whose text is `lib` (`TextOk.off`: a
directive with bytes at a place of `lib` is data, and the loop has none). -/
theorem loopOff (hT : TextOk lib) {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) {j : Nat}
    (hj : j < Closure0Closure1Closure12.code.length) (hz : 0 < Host.layout.size (k + j)) :
    ¬ lib (Host.addrOf (k + j)) := by
  intro hl
  have hg : Host.prog[k + j]? = some Closure0Closure1Closure12.code[j] :=
    (List.isInfixAt_iff_getElem?.mp hp.1) j hj
  have hD := hT.off _ _ hg hz hl
  have hb := List.all_eq_true.mp loop_noData _ (List.getElem_mem hj)
  revert hD hb
  generalize Closure0Closure1Closure12.code[j] = d
  cases d <;> simp [isDataB, IsData]

/-- **A walk of the loop's frame is a run within `RW`** off the library (`wsegL` with `loopOff` for
`LibOffProg`). -/
theorem wsegT (hT : TextOk lib) {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) {tb sp : BitVec 64}
    {Lg : G → Prop} {F : BitVec 64 → Prop} (hF : ∀ q, F q → ¬ InRange (wframe sp) 80 q) {Q : MachineState → Prop}
    {s : MachineState} (h : Eventually (PAcc k sp) Q s) :
    Eventually (fun s P ↦ PStep lib Call Spawn k tb F sp Lg s P ∧ ¬ lib s.pc) Q s :=
  Eventually.of_imp (fun s _ hs ↦
    have ⟨j, h1, h2, h3, h4⟩ := hs.2
    have hl : ¬ lib s.pc := by rw [h1]; exact loopOff hT hp h4 h2
    ⟨⟨Lift.stepAt_of_acc (fun _ _ h ↦ h) (fun _ _ _ _ h h₁ h₂ hag ↦ Lift.ag_resp h h₁ h₂ hag)
      (fun _ h ↦ DrainWalk.mem_bytesOf h) hF hl hs.1, j, h1, h2, h3⟩, hl⟩) h

end

/-! ## The cycle's walks, each to its one leaf -/

section
variable [Host] {k : Nat} {f : PF} (hp : Placed Closure0Closure1Closure12.code k)
  (hnw : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
include hp hnw

/-- **After the futex returned `0`** (174): to the `lock cmpxchgl` (154), EAX `1` (`NOTIFIED`, the value it takes
back). -/
theorem prun174z {u : MachineState} (hu : PAt k f 174 u) (h0 : reg u.data .rax = 0#64) :
    Eventually (PAcc k f.sp) (fun st ↦ PAt k f 154 st ∧ reg st.data .r12 = reg u.data .r12 ∧
      reg st.data .r13 = reg u.data .r13 ∧ reg st.data .rax = 1#64) u :=
  wwalkP (ret := (Host.addrOf (k + 177)).toBitVec) hp hnw w174 hu ⟨trivial, rfl, trivial⟩
    ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ hk ↦ .done _ ⟨leaf_pat hs rfl hk hq, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl,
        hs.regs .rax _ rfl⟩,
      fun _ ⟨_, hc, _⟩ _ ↦ by
        exfalso
        simp only [CondsOk, AllOf] at hc
        revert hc
        show ¬ ((SBool.msb .W64 (Sym.bin .and .W64 (.reg .rax) (.reg .rax))).not.eval _ = false ∧ True)
        simp [SBool.eval, Sym.eval, BinOp.apply, h0, NativeRustcX64.reg] at *, trivial⟩

/-- **After the failed `lock cmpxchgl`** (155), ZF clear: past the `je`, `24(%rsp)` zeroed, to the parker's load
(160). -/
theorem prun155n {u : MachineState} (hu : PAt k f 155 u) (hz : u.data.status.zf = false) :
    Eventually (PAcc k f.sp) (fun st ↦ PAt k f 160 st ∧ reg st.data .r12 = reg u.data .r12 ∧
      reg st.data .r13 = reg u.data .r13 ∧ Z24 f st.data.dmem) u :=
  wwalkP (ret := 0) hp hnw w155 hu ⟨trivial, trivial, trivial⟩ ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ _ ↦ by
        exfalso
        simp only [CondsOk, AllOf] at hc
        exact absurd hc.1 (by simp [SBool.eval, Env.ofMachine, hz]),
      fun _ ⟨hs, _, hq⟩ hk ↦ .done _ ⟨leaf_pat hs rfl hk hq, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl,
        leaf_z24w hs rfl⟩, trivial⟩

/-- **After the parker's load** (161), EAX `PARKED` (`-1`), `24(%rsp)` zero and R13 a multiple of 4: to the futex
call through RBX, with the pinned wait's arguments and ECX `PARKED` (the value it waits on). -/
theorem prun161p {u : MachineState} (hu : PAt k f 161 u) (hz : Z24 f u.data.dmem)
    (h13 : (reg u.data .r13).toNat % 4 = 0) (hax : reg u.data .rax = 4294967295#64) :
    Eventually (PAcc k f.sp) (fun st ↦
      PCall k f.sp (Kraken.label! "syscall") 174 st ∧ PK f st ∧ reg st.data .r12 = reg u.data .r12 ∧
        reg st.data .r13 = reg u.data .r13 ∧ WaitArgs st.data ∧ Z24 f st.data.dmem ∧
        reg st.data .rcx = 4294967295#64 ∧ reg st.data .rsi = reg u.data .r13) u :=
  wwalkP (ret := (Host.addrOf (k + 174)).toBitVec) hp hnw w161 hu ⟨trivial, rfl, trivial⟩
    ⟨by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ _ ↦ by
        exfalso
        simp only [CondsOk, AllOf] at hc
        revert hc
        simp [SBool.eval, Sym.eval, CmpOp.apply, Env.ofMachine, NativeRustcX64.reg] at hax ⊢
        simp [hax, low],
      fun st ⟨hs, _, hq⟩ hk ↦ (by
        have hc := leaf_call hnw hu.wat hs rfl hq.1 hq.2
        refine .done _ ⟨⟨hc.1.trans ?_, hc.2⟩, hk, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl, ?_,
          leaf_z24 hnw hu.pk.mapped hz hs (by decide +kernel), hs.regs .rcx _ rfl, hs.regs .rsi _ rfl⟩
        · show Int64.ofBitVec (reg u.data .rbx) = _
          rw [hu.pk.rbx]; rfl
        · have hl : (envW f.sp u.data (Host.addrOf (k + 174)).toBitVec).load 0 32 1 = 0#64 := by
            show (Sym.load 0 32 1).eval _ = _
            have hz' : u.data.dmem[wframe f.sp + 32#64]? = some 0 := by
              rw [← Std.ExtHashMap.get?_eq_getElem?]; exact hz
            rw [Start.load_frame hu.pk.mapped (by decide)]
            simp [wordOf, hz']
          have ha : ∀ j, j < 8 → rspOf st.data + 8#64 + BitVec.ofNat 64 j = wframe f.sp + BitVec.ofNat 64 (8 + j) :=
            fun j hj ↦ by rw [hc.2.2.1]; simp only [wframe]; bv_omega
          refine ⟨(congrArg BitVec.toNat (hs.regs .rdi _ rfl)).trans rfl,
            (congrArg BitVec.toNat (hs.regs .rdx _ rfl)).trans rfl, ?_, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
          · rw [show reg st.data .rsi = reg u.data .r13 from hs.regs .rsi _ rfl]; exact h13
          · refine (hs.regs .r8 _ rfl).trans ?_
            simp [Sym.eval, SBool.eval, CmpOp.apply, hl, low]
          · rw [ha j (by omega)]; exact hk.mapped _ (by omega)
          · have hfw : findWrite 0 (8 + j) w161.S1.mem = some (.lit 4294967295, j) := by
              interval_cases j <;> decide +kernel
            rw [ha j (by omega), hs.mem 0 (wframe f.sp) 80 rfl (8 + j) (by omega), memByte_lit hfw]
            interval_cases j <;> decide +kernel), trivial⟩

end

/-! ## The cycle's two cut steps, with their values -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {k : Nat} {f : PF} (hT : TextOk lib) (hp : Placed Closure0Closure1Closure12.code k)
  (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64) {tb : BitVec 64} {Lg : G → Prop} {F : BitVec 64 → Prop}
include hT hp hnf

/-- **The parker's `lock cmpxchgl` on `PARKED`** (154), EAX `1` (`NOTIFIED`): it fails, a step within equality to 155
with ZF clear, memory as it was, R12 and R13 kept. -/
theorem cas154f {st : MachineState} (hu : PAt k f 154 st) {a : BitVec 64} (h13 : reg st.data .r13 = a)
    (hax : reg st.data .rax = 1#64) (hmap : Mapped st.data.dmem a 4) (hnwa : a.toNat + 4 ≤ 2 ^ 64)
    (hfa : (wframe f.sp).toNat + 80 ≤ a.toNat ∨ a.toNat + 4 ≤ (wframe f.sp).toNat) (hF : ∀ q, F q → ¬ InRange a 4 q)
    (hw : wordOf st.data.dmem a 4 = 4294967295) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 155 st' ∧ reg st'.data .r12 = reg st.data .r12 ∧ reg st'.data .r13 = a ∧
        st'.data.status.zf = false ∧ st'.data.dmem = st.data.dmem) := by
  have hst : st = ⟨st.data, Host.addrOf (k + 154)⟩ := by rw [← hu.pc]
  have hwf := envA_wf hmap hnwa
  have hm : Match (envA st.data a 4) (tAt .r13 4 0) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show reg st.data .r13 = a + BitVec.ofInt 64 (-((0 : Int))); rw [h13]; simp, trivial⟩ trivial trivial trivial
  have hk := Sym.Cfg.placed_infix hp casPD_at
  have hz : 0 < Host.layout.size (k + 154) := by
    unfold Kraken.Layout.size
    rw [hk.cons.1]
    exact Host.layout.instrSize_pos _
  have h := Kraken.Effects.AllAcc.mono (fun _ h ↦ envA_in (by decide) h)
    (fun _ ⟨r, b, n', hr, _, i, hi, hq⟩ ↦ envA_in (by decide) ⟨r, b, n', hr, i, hi, hq⟩)
    (DrainWalk.step1Acc_of_interp hk hz (ok_lockCmpxchgFork ⟨Host.addrOf (k + 154), Host.addrOf (k + 154 + 1)⟩
      hwf.toWFRo hm casPR_eq))
  rw [← hst] at h
  have hl4 : (Sym.load 0 0 4).eval (envA st.data a 4) = 4294967295#64 := by
    rw [Start.load_frame hmap (Nat.le_refl _), BitVec.add_zero, hw]
  refine stepAt_eq (wl := DrainWalk.bytesOf a 4) (fun _ hq ↦ DrainWalk.mem_bytesOf hq) hF
    (by rw [hu.pc]; exact loopOff hT hp (by decide +kernel) hz) (Kraken.Effects.AllAcc.post (fun st' ⟨hs, hpc⟩ ↦ ?_) h)
  rcases hs with ⟨-, hc⟩ | ⟨hs, -⟩
  · exfalso
    revert hc
    show ¬ (SBool.cmp .eq .W32 (.reg .rax) (.load 0 0 4)).eval (envA st.data a 4) = true
    simp only [SBool.eval, CmpOp.apply, hl4]
    simp [Sym.eval, Env.ofMachine, envA, NativeRustcX64.reg] at hax ⊢
    simp [hax, low]
  · exact ⟨acc_pat (m := st.data) (pc := st.pc) hu.pk hu.rsp hs casPR_ok.2.1 hmap hnwa hfa hnf hpc,
      hs.regs .r12 _ casPR_ok.2.2.2.1, (hs.regs .r13 _ casPR_ok.2.2.2.2.2).trans (by simp [Sym.eval]),
      hs.flags.2.1 _ rfl, hs.dmem_eq_ro hwf.toWFRo (by decide +kernel)⟩

/-- **The parker's load** (160): a step within equality to 161, EAX the word, memory as it was, R12 and R13 kept. -/
theorem load160v {st : MachineState} (hu : PAt k f 160 st) {a : BitVec 64} (h13 : reg st.data .r13 = a)
    (hmap : Mapped st.data.dmem a 4) (hnwa : a.toNat + 4 ≤ 2 ^ 64)
    (hfa : (wframe f.sp).toNat + 80 ≤ a.toNat ∨ a.toNat + 4 ≤ (wframe f.sp).toNat) (hF : ∀ q, F q → ¬ InRange a 4 q) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 161 st' ∧ reg st'.data .r12 = reg st.data .r12 ∧ reg st'.data .r13 = a ∧
        reg st'.data .rax = BitVec.ofNat 64 (wordOf st.data.dmem a 4) ∧ st'.data.dmem = st.data.dmem) := by
  have hst : st = ⟨st.data, Host.addrOf (k + 160)⟩ := by rw [← hu.pc]
  have hz : 0 < Host.layout.size (k + 160) := by
    unfold Kraken.Layout.size
    rw [(Sym.Cfg.placed_infix hp (show Closure0Closure1Closure12.code[160]? = _ from rfl)).cons.1]
    exact Host.layout.instrSize_pos _
  have h := acc_at (k := k) hp ok160 (by rw [h13]; simp) hmap hnwa (by decide)
  rw [← hst] at h
  refine stepAt_post (fun st' ⟨h1, hs⟩ ↦ ⟨h1, hs.regs .r12 _ rfl, (hs.regs .r13 _ rfl).trans (by simp [Sym.eval]),
      (hs.regs .rax _ rfl).trans (by rw [Start.load_frame hmap (Nat.le_refl _), BitVec.add_zero]),
      hs.dmem_eq_ro (envA_wf hmap hnwa).toWFRo (by decide +kernel)⟩)
    (cut_acc (loopOff hT hp (by decide +kernel) hz) hu hnf h (by decide +kernel) hmap hnwa hfa hF)

end

/-! ## The cycle, at the state level -/

/-- **The cycle's data**: the workers' loop at `k`, worker `i`'s parking data `f` (its loop's RSP, the pool,
`CURRENT`'s address, `q56`, the remembered generation), its `Thread` `cur` (the parker's word at `cur + 40`), its
block `tb`, its `errno` word `off` from it, the runtime `rt`, the library's state `g0` (which the cycle keeps). -/
structure Cyc (G : Type) where
  k : Nat
  f : PF
  cur : BitVec 64
  tb : BitVec 64
  off : BitVec 64
  rt : Runtime
  i : Nat
  g0 : G

namespace Cyc
variable {G : Type} (c : Cyc G)

/-- The parker's word. -/
abbrev pk : BitVec 64 := c.cur + 40#64

/-- The worker's loop frame. -/
abbrev Fr (q : BitVec 64) : Prop := InRange (wframe c.f.sp) 80 q

/-- The bytes the cycle may write: the frame and the parker's word. -/
abbrev Wb (q : BitVec 64) : Prop := c.Fr q ∨ InRange c.pk 4 q

section
variable [Host]

/-- At the `lock cmpxchgl` (154), EAX `NOTIFIED`. -/
def C154 (s : MachineState) : Prop :=
  PAt c.k c.f 154 s ∧ reg s.data .r12 = c.cur ∧ reg s.data .r13 = c.pk ∧ reg s.data .rax = 1#64

/-- At the parker's load (160). -/
def C160 (s : MachineState) : Prop :=
  PAt c.k c.f 160 s ∧ reg s.data .r12 = c.cur ∧ reg s.data .r13 = c.pk ∧ Z24 c.f s.data.dmem

/-- At the futex call, waiting on the parker's word for `PARKED`. -/
def FutV (s : MachineState) : Prop :=
  FutAt c.k c.f c.cur s ∧ reg s.data .rcx = 4294967295#64 ∧ reg s.data .rsi = c.pk

/-- The cycle's cuts. -/
def Tgt (s : MachineState) : Prop := c.C154 s ∨ c.C160 s ∨ c.FutV s

end
end Cyc

section
variable [Host] (lib : Int64 → Prop) {G : Type} (Call : LibCalls G)
  (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop)

/-- A step of the cycle's walks: on the frame alone, off the library. -/
abbrev CStep (c : Cyc G) (s : MachineState) (P : MachineState → Prop) : Prop :=
  PStep lib Call Spawn c.k c.tb (fun q ↦ ¬ c.Fr q) c.f.sp (· = c.g0) s P ∧ ¬ lib s.pc

/-- **Where the worker stands in its cycle**: asleep or woken at the futex call, its buffer empty, or running on a
walk to one of the cycle's cuts. -/
inductive CPos (c : Cyc G) (S : Sys MachineState DataMem Ent G) : Prop
  | sleep (t : Thr MachineState) : S.thr c.i = some t → t.tb = c.tb → t.mode = .asleep c.pk → S.buf c.i = [] →
      c.FutV (view t.st S.mem) → CPos c S
  | woken (t : Thr MachineState) : S.thr c.i = some t → t.tb = c.tb → t.mode = .woken → S.buf c.i = [] →
      c.FutV (view t.st S.mem) → CPos c S
  | walk (t : Thr MachineState) (s : MachineState) : S.thr c.i = some t → t.tb = c.tb → t.mode = .run →
      Lift.At (RW c.f.sp) t (S.view (arch lib Call Spawn) c.i) s → Eventually (CStep lib Call Spawn c) c.Tgt s →
      CPos c S

/-- **The cycle's invariant** from the state `S0`: the other threads as in `S0`, their buffers empty; the library's
state `g0`; the worker's buffer on its frame and parker only; its view `M0` off its frame; where it stands. -/
structure CycInv (c : Cyc G) (M0 : DataMem) (S0 S : Sys MachineState DataMem Ent G) : Prop where
  others : ∀ j, j ≠ c.i → S.thr j = S0.thr j ∧ S.buf j = []
  glib : S.lib = c.g0
  buf : ∀ e ∈ (S.buf c.i).flatten, ∀ y ∈ e.bytes, c.Wb y.1
  view : ∀ q, ¬ c.Fr q → (S.view (arch lib Call Spawn) c.i).get? q = M0.get? q
  pos : CPos lib Call Spawn c S

/-- **What the cycle needs**: the library's text, `syscall` and the spawns at its places, the futex's contract, the
library's state in order and owning nothing; the loop placed; the frame not wrapping, the loop's RSP 16-aligned, the
stack budget below the frame mapped in `M0`; the parker's word `PARKED` in `M0`, aligned, apart from the frame. -/
structure CycHyp (c : Cyc G) (M0 : DataMem) : Prop where
  hT : TextOk lib
  hp : Placed Closure0Closure1Closure12.code c.k
  hsys : lib (Kraken.label! "syscall")
  hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc
  FC : FutexCalls c.rt Call c.off
  ok : Call.ok c.g0
  own : ∀ q, ¬ Call.own c.g0 q
  nwF : (wframe c.f.sp).toNat + 80 ≤ 2 ^ 64
  al : c.f.sp.toNat % 16 = 0
  nb : c.rt.budget ≤ (wframe c.f.sp).toNat
  stk : Mapped M0 (wframe c.f.sp - BitVec.ofNat 64 c.rt.budget) c.rt.budget
  mapPk : Mapped M0 c.pk 4
  wordPk : wordOf M0 c.pk 4 = 4294967295
  nwPk : c.pk.toNat + 4 ≤ 2 ^ 64
  apPk : (wframe c.f.sp).toNat + 80 ≤ c.pk.toNat ∨ c.pk.toNat + 4 ≤ (wframe c.f.sp).toNat
  alPk : c.pk.toNat % 4 = 0

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {c : Cyc G} {M0 : DataMem}

omit [Host] in
/-- A flush leaves the flushing thread's view as it was. -/
theorem pop_view {L M B G : Type} (A : Arch L M B G) (S : Sys L M B G) (i : Nat) :
    (S.pop A i).view A i = S.view A i := by
  unfold Sys.pop Sys.view Arch.view
  split <;> rename_i h <;> simp [h]

omit [Host] in
/-- A flush keeps the other threads' buffers and the library's state. -/
theorem pop_other {L M B G : Type} (A : Arch L M B G) (S : Sys L M B G) (i : Nat) :
    (∀ j, j ≠ i → (S.pop A i).buf j = S.buf j) ∧ (S.pop A i).lib = S.lib := by
  unfold Sys.pop
  split <;> exact ⟨fun j hj ↦ by simp [hj], rfl⟩

omit [Host] in
/-- A flush keeps only entries the buffer held. -/
theorem pop_sub {L M B G : Type} (A : Arch L M B G) (S : Sys L M B G) (i : Nat) :
    ∀ e ∈ ((S.pop A i).buf i).flatten, e ∈ (S.buf i).flatten := by
  unfold Sys.pop
  split <;> rename_i h <;> simp_all

/-- A step of thread `i` off the library keeps every other thread and buffer. -/
theorem step_others (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {S S' : Sys MachineState DataMem Ent G} {i : Nat}
    {t : Thr MachineState} (h : Step (arch lib Call Spawn) i S S') (ht : S.thr i = some t) (hl : ¬ lib t.st.pc) :
    ∀ j, j ≠ i → S'.thr j = S.thr j ∧ S'.buf j = S.buf j := by
  intro j hj
  cases h with
  | exec => simp [Sys.set, hj]
  | execD => simp [Sys.set, hj]
  | sleep => simp [Sys.set, hj]
  | spurious => simp [Sys.set, hj]
  | resume => simp [Sys.set, hj]
  | wake _ _ ht' _ _ hk =>
    rw [ht] at ht'; cases ht'
    simp only [arch] at hk
    split at hk
    · rename_i hc; exact absurd (hc.1 ▸ hsys) hl
    · cases hk
  | spawn _ ht' _ _ _ hsp' => rw [ht] at ht'; cases ht'; exact absurd (hsp _ _ _ _ _ _ hsp'.1) hl

omit [Host] in
theorem wordOf_congr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ j < n, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) : wordOf d' a n = wordOf d a n := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun j hj ↦ by rw [h j (List.mem_range.mp hj)]

/-- The parker's bytes are off the frame. -/
theorem pk_off (H : CycHyp lib Call Spawn c M0) {j : Nat} (hj : j < 4) : ¬ c.Fr (c.pk + BitVec.ofNat 64 j) := by
  have := H.apPk; have := H.nwPk; have := H.nwF
  simp only [Cyc.Fr, InRange, wframe] at *
  bv_omega

/-- **A flush of the worker** keeps the invariant. -/
theorem cyc_flush {S0 S : Sys MachineState DataMem Ent G} (I : CycInv lib Call Spawn c M0 S0 S)
    (hb : S.buf c.i ≠ []) : CycInv lib Call Spawn c M0 S0 (S.pop (arch lib Call Spawn) c.i) := by
  have hv := pop_view (arch lib Call Spawn) S c.i
  have ho := pop_other (arch lib Call Spawn) S c.i
  refine ⟨fun j hj ↦ ?_, ho.2.trans I.glib, fun e he ↦ I.buf e (pop_sub _ S c.i e he), fun q hq ↦ hv ▸ I.view q hq,
    ?_⟩
  · rw [ho.1 j hj, Lift.flush_thr (A := arch lib Call Spawn) (.head hb)]; exact I.others j hj
  · rcases I.pos with ⟨t, _, _, _, h0, _⟩ | ⟨t, _, _, _, h0, _⟩ | ⟨t, s, ht, htb, hm, hat, he⟩
    · exact absurd h0 hb
    · exact absurd h0 hb
    · exact .walk t s (by rw [Lift.flush_thr (A := arch lib Call Spawn) (.head hb)]; exact ht) htb hm (hv ▸ hat) he

/-- **A wake-up for no reason** keeps the invariant. -/
theorem cyc_spurious {S0 S : Sys MachineState DataMem Ent G} (I : CycInv lib Call Spawn c M0 S0 S)
    {t : Thr MachineState} (ht : S.thr c.i = some t) (htb : t.tb = c.tb) (hm : t.mode = .asleep c.pk)
    (hb : S.buf c.i = []) (hf : c.FutV (view t.st S.mem)) :
    ∃ S', Step (arch lib Call Spawn) c.i S S' ∧ CycInv lib Call Spawn c M0 S0 S' := by
  refine ⟨_, .spurious ht hm, fun j hj ↦ ?_, I.glib, fun e he ↦ ?_, fun q hq ↦ ?_,
    .woken { t with mode := .woken } (by simp [Sys.set]) htb rfl (by simp [Sys.set, hb]) hf⟩
  · simp only [Sys.set, hj, ite_false]; exact I.others j hj
  · simp [Sys.set, hb] at he
  · have := I.view q hq
    simp only [Sys.view, Sys.set, ite_true] at this ⊢
    exact this

/-- The futex's return from the call's state `m`: RAX `0`, RSP popped, memory and the rest as they were. -/
def futRet (m : MachineData) : MachineState :=
  ⟨{ m with regs := (m.regs.set64 .rax 0#64).set64 .rsp (rspOf m + 8#64) }, retOf m⟩

omit [Host] in
theorem futRet_reg (m : MachineData) {r : Reg64} (h1 : r ≠ .rax) (h2 : r ≠ .rsp) :
    reg (futRet m).data r = reg m r := by
  show ((m.regs.set64 .rax 0#64).set64 .rsp _).get64 r = m.regs.get64 r
  rw [Sym.get64_set64_ne _ _ (Ne.symm h2), Sym.get64_set64_ne _ _ (Ne.symm h1)]

/-- The worker's view at the futex call holds the stack the call needs. -/
theorem fut_stack (H : CycHyp lib Call Spawn c M0) {m : MachineData} (hrsp : rspOf m = c.f.sp - 8#64)
    (hfr : Mapped m.dmem (wframe c.f.sp) 80) (hs : ∀ q, ¬ c.Fr q → m.dmem.get? q = M0.get? q) :
    StackOk m c.rt.budget ∧ (rspOf m).toNat % 16 = 8 := by
  have hnf := H.nwF; have hal := H.al; have hnb := H.nb
  have hw : rspOf m = wframe c.f.sp := hrsp
  refine ⟨⟨by rw [hw]; exact hnb, by rw [hw]; omega, fun j hj ↦ ?_⟩, by rw [hrsp]; simp only [wframe] at hnf; bv_omega⟩
  rw [hw]
  rcases Nat.lt_or_ge j c.rt.budget with h | h
  · have hq : ¬ c.Fr (wframe c.f.sp - BitVec.ofNat 64 c.rt.budget + BitVec.ofNat 64 j) := by
      simp only [Cyc.Fr, InRange, wframe] at *; bv_omega
    rw [hs _ hq]; exact H.stk j h
  · have e : wframe c.f.sp - BitVec.ofNat 64 c.rt.budget + BitVec.ofNat 64 j =
        wframe c.f.sp + BitVec.ofNat 64 (j - c.rt.budget) := by
      simp only [wframe] at *; bv_omega
    rw [e]; exact hfr _ (by omega)

/-- **The futex's return `0` is a move of the call**, the library's state kept, no entry. -/
theorem fut_moves (H : CycHyp lib Call Spawn c M0) {t : Thr MachineState} {d : DataMem}
    (hf : c.FutV (view t.st d)) (hs : ∀ q, ¬ c.Fr q → d.get? q = M0.get? q) :
    Moves (arch lib Call Spawn) t.tb c.g0 (t.st, d) c.g0 (futRet (view t.st d).data, []) := by
  obtain ⟨⟨hcl, hpk, -, -, hw, -⟩, -, -⟩ := hf
  have hpc : t.st.pc = Kraken.label! "syscall" := hcl.1
  obtain ⟨-, -, hiff, -⟩ := (H.FC t.tb c.g0 (view t.st d) hcl.1).2 hw
  obtain ⟨hsok, h16⟩ := fut_stack H hcl.2.2.1 hpk.mapped hs
  have hl : lib t.st.pc := by rw [hpc]; exact H.hsys
  refine ⟨.inl ⟨hl, (hiff _).2 ⟨hcl.1, H.ok, hsok, hpk.df, h16, fun q _ ↦ H.own q, hw, fun _ _ _ _ _ ↦ trivial⟩⟩,
    fun P hP ↦ ?_⟩
  rcases hP with ⟨-, hc⟩ | ⟨hl', -⟩
  · obtain ⟨-, -, -, -, -, -, -, hall⟩ := (hiff _).1 hc
    refine hall c.g0 (futRet (view t.st d).data) ⟨rfl, by show ((_ : Reg64s).set64 .rsp _).get64 .rsp = _; exact Sym.get64_set64_self _ _ _, fun _ _ ↦ rfl,
      ⟨fun r hr ↦ futRet_reg _ (by rintro rfl; exact absurd hr (by decide)) (by rintro rfl; exact absurd hr (by decide)),
        fun _ _ h ↦ h⟩, fun _ _ h ↦ h, hpk.df, rfl, .inl ⟨?_, fun _ _ ↦ rfl⟩⟩ [] ⟨rfl, List.nodup_nil, by simp⟩
    show ((_ : Reg64s).set64 .rsp _).get64 .rax = _
    rw [Sym.get64_set64_ne _ _ (by decide), Sym.get64_set64_self]
  · exact absurd hl hl'

/-- The worker's view off its frame is `M0` when its buffer is empty: memory. -/
theorem mem_off {S0 S : Sys MachineState DataMem Ent G} (I : CycInv lib Call Spawn c M0 S0 S)
    (hb : S.buf c.i = []) : ∀ q, ¬ c.Fr q → S.mem.get? q = M0.get? q := fun q hq ↦ by
  have := I.view q hq
  simp only [Sys.view, Arch.view, hb, List.flatten_nil, List.foldl_nil] at this
  exact this

/-- **The futex returns `0`** to the woken worker: the invariant, on its walk from 174. -/
theorem cyc_resume (H : CycHyp lib Call Spawn c M0) {S0 S : Sys MachineState DataMem Ent G}
    (I : CycInv lib Call Spawn c M0 S0 S) {t : Thr MachineState} (ht : S.thr c.i = some t) (htb : t.tb = c.tb)
    (hm : t.mode = .woken) (hb : S.buf c.i = []) (hf : c.FutV (view t.st S.mem)) :
    ∃ S', Step (arch lib Call Spawn) c.i S S' ∧ CycInv lib Call Spawn c M0 S0 S' := by
  have hmv := fut_moves H hf (mem_off I hb)
  rw [← I.glib] at hmv
  obtain ⟨⟨hcl, hpk, h12, h13, -, -⟩, -, -⟩ := hf
  let l := futRet (view t.st S.mem).data
  have hu : PAt c.k c.f 174 l := ⟨hcl.2.1, by
      show ((_ : Reg64s).set64 .rsp _).get64 .rsp = _
      rw [Sym.get64_set64_self, hcl.2.2.1, BitVec.sub_add_cancel],
    pk_of_same hpk (futRet_reg _ (by decide) (by decide)) (futRet_reg _ (by decide) (by decide))
      (futRet_reg _ (by decide) (by decide)) rfl fun _ _ ↦ rfl⟩
  have hax : reg l.data .rax = 0#64 := by
    show ((_ : Reg64s).set64 .rsp _).get64 .rax = _
    rw [Sym.get64_set64_ne _ _ (by decide), Sym.get64_set64_self]
  have hev := eventually_weaken _ _ c.Tgt _ (fun st ⟨h1, h2, h3, h4⟩ ↦ .inl ⟨h1,
      h2.trans ((futRet_reg _ (by decide) (by decide)).trans h12),
      h3.trans ((futRet_reg _ (by decide) (by decide)).trans h13), h4⟩)
    (wsegT (Call := Call) (Spawn := Spawn) (tb := c.tb) (Lg := (· = c.g0)) (F := fun q ↦ ¬ c.Fr q) H.hT H.hp
      (fun _ hF hq ↦ hF hq)
      (prun174z H.hp H.nwF hu hax))
  refine ⟨_, .resume ht hm hb hmv rfl, fun j hj ↦ ?_, I.glib, fun e he ↦ ?_, fun q hq ↦ ?_,
    .walk { t with st := l, mode := .run } l (by simp [Sys.set, l]) htb rfl ⟨rfl, fun q _ ↦ ?_⟩ hev⟩
  · simp only [Sys.set, hj, ite_false]; exact I.others j hj
  · simp [Sys.set] at he
  · simp only [Sys.view, Sys.set, ite_true, Arch.view, List.flatten_nil, List.foldl_nil]
    exact mem_off I hb q hq
  · simp [Sys.view, Sys.set, Arch.view, l, futRet, view]

/-- **A step of a walk** keeps the invariant, the worker on the walk's rest. -/
theorem cyc_walk (H : CycHyp lib Call Spawn c M0) {S0 S : Sys MachineState DataMem Ent G}
    (I : CycInv lib Call Spawn c M0 S0 S) {t : Thr MachineState} {s : MachineState} {mid : MachineState → Prop}
    (ht : S.thr c.i = some t) (htb : t.tb = c.tb) (hm : t.mode = .run)
    (hat : Lift.At (RW c.f.sp) t (S.view (arch lib Call Spawn) c.i) s) (hb : S.buf c.i = [])
    (hs : CStep lib Call Spawn c s mid) (hrest : ∀ s', mid s' → Eventually (CStep lib Call Spawn c) c.Tgt s') :
    ∃ S', Step (arch lib Call Spawn) c.i S S' ∧ CycInv lib Call Spawn c M0 S0 S' := by
  have hpc : t.st.pc = s.pc := congrArg (·.pc) hat.1
  have hl : ¬ lib t.st.pc := hpc ▸ hs.2
  have H2 := Lift.can_step_buf (Lg := (· = c.g0)) H.hsys H.hsp ht htb hm hat I.glib hs.1.1
  obtain ⟨t', ht', -, S', hst⟩ := H2.1 (.inl hb)
  rw [ht] at ht'; cases ht'
  have hlib : S'.lib = c.g0 := (Lift.step_lib_nolib H.hsys H.hsp hst ht hl).trans I.glib
  obtain ⟨l, hl', -, ⟨m₁, hm₁, hag₁, heq₁⟩, hK, hbuf⟩ := H2.2 S' hst hlib
  refine ⟨S', hst, fun j hj ↦ ?_, hlib, fun e he y hy ↦ ?_, fun q hq ↦ ?_,
    .walk { t with st := l } ⟨m₁, l.pc⟩ hl' htb hm (Lift.at_end hag₁ heq₁) (hrest _ hm₁)⟩
  · rw [(step_others H.hsys H.hsp hst ht hl j hj).1, (step_others H.hsys H.hsp hst ht hl j hj).2]
    exact I.others j hj
  · rcases hbuf e he with h | h
    · simp [hb] at h
    · exact .inl (Classical.not_not.mp (h y hy))
  · rw [hK q ⟨hq, fun h ↦ H.own q (hlib ▸ h)⟩]; exact I.view q hq

theorem pos154 {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) : 0 < Host.layout.size (k + 154) := by
  unfold Kraken.Layout.size
  rw [(Sym.Cfg.placed_infix hp casPD_at).cons.1]
  exact Host.layout.instrSize_pos _

theorem pos160 {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) : 0 < Host.layout.size (k + 160) := by
  unfold Kraken.Layout.size
  rw [(Sym.Cfg.placed_infix hp (show Closure0Closure1Closure12.code[160]? = _ from rfl)).cons.1]
  exact Host.layout.instrSize_pos _

/-- The parker's word on the worker's view: mapped, `PARKED`. -/
theorem pk_view (H : CycHyp lib Call Spawn c M0) {V : DataMem} (hV : ∀ q, ¬ c.Fr q → V.get? q = M0.get? q) :
    Mapped V c.pk 4 ∧ wordOf V c.pk 4 = 4294967295 := by
  have hVM : ∀ j < 4, V.get? (c.pk + BitVec.ofNat 64 j) = M0.get? (c.pk + BitVec.ofNat 64 j) :=
    fun j hj ↦ hV _ (pk_off H hj)
  exact ⟨fun j hj ↦ by rw [hVM j hj]; exact H.mapPk j hj, (wordOf_congr hVM).trans H.wordPk⟩

/-- **The failed `lock cmpxchgl`** keeps the invariant, the worker on its walk from 155. -/
theorem cyc_cut154 (H : CycHyp lib Call Spawn c M0) {S0 S : Sys MachineState DataMem Ent G}
    (I : CycInv lib Call Spawn c M0 S0 S) {t : Thr MachineState} {s : MachineState}
    (ht : S.thr c.i = some t) (htb : t.tb = c.tb) (hm : t.mode = .run)
    (hat : Lift.At (RW c.f.sp) t (S.view (arch lib Call Spawn) c.i) s) (hb : S.buf c.i = []) (hc : c.C154 s) :
    ∃ S', Step (arch lib Call Spawn) c.i S S' ∧ CycInv lib Call Spawn c M0 S0 S' := by
  have hsv : view t.st (S.view (arch lib Call Spawn) c.i) = view s (S.view (arch lib Call Spawn) c.i) := hat.1
  have hfr : ∀ q, InRange (wframe c.f.sp) 80 q →
      (S.view (arch lib Call Spawn) c.i).get? q = s.data.dmem.get? q := fun q hq ↦ (hat.2 q (.inl hq)).symm
  have hpat : PAt c.k c.f 154 (view t.st (S.view (arch lib Call Spawn) c.i)) := hsv ▸ pat_move hc.1 hfr
  obtain ⟨hmap, hw⟩ := pk_view H I.view
  have hs := cas154f (Call := Call) (Spawn := Spawn) (tb := c.tb) (Lg := (· = c.g0)) (F := fun q ↦ ¬ c.Wb q)
    H.hT H.hp H.nwF hpat (by rw [hsv]; exact hc.2.2.1) (by rw [hsv]; exact hc.2.2.2) hmap H.nwPk H.apPk
    (fun q hq hin ↦ hq (.inr hin)) hw
  have hl : ¬ lib t.st.pc := by
    rw [show t.st.pc = _ from hpat.pc]; exact loopOff H.hT H.hp (by decide +kernel) (pos154 H.hp)
  have H2 := Lift.can_step_buf (R := fun d₁ d₂ ↦ d₂ = d₁) (s := view t.st (S.view (arch lib Call Spawn) c.i))
    H.hsys H.hsp ht htb hm ⟨rfl, rfl⟩ I.glib hs
  obtain ⟨t', ht', -, S', hst⟩ := H2.1 (.inl hb)
  rw [ht] at ht'; cases ht'
  have hlib : S'.lib = c.g0 := (Lift.step_lib_nolib H.hsys H.hsp hst ht hl).trans I.glib
  obtain ⟨l, hl', -, ⟨m₁, ⟨h155, h12, h13, hzf, hmem⟩, hag₁, heq₁⟩, -, hbuf⟩ := H2.2 S' hst hlib
  have hv' : S'.view (arch lib Call Spawn) c.i = S.view (arch lib Call Spawn) c.i := hag₁.trans hmem
  have hev := eventually_weaken _ _ c.Tgt _ (fun st ⟨h1, h2, h3, h4⟩ ↦ .inr (.inl ⟨h1,
      h2.trans (h12.trans (by rw [hsv]; exact hc.2.1)), h3.trans h13, h4⟩))
    (wsegT (Call := Call) (Spawn := Spawn) (tb := c.tb) (Lg := (· = c.g0)) (F := fun q ↦ ¬ c.Fr q) H.hT H.hp
      (fun _ hF hq ↦ hF hq) (prun155n H.hp H.nwF h155 hzf))
  refine ⟨S', hst, fun j hj ↦ ?_, hlib, fun e he y hy ↦ ?_, fun q hq ↦ by rw [hv']; exact I.view q hq,
    .walk { t with st := l } ⟨m₁, l.pc⟩ hl' htb hm (Lift.at_end (fun q _ ↦ by rw [show S'.view (arch lib Call Spawn) c.i = m₁.dmem from hag₁]) heq₁) hev⟩
  · rw [(step_others H.hsys H.hsp hst ht hl j hj).1, (step_others H.hsys H.hsp hst ht hl j hj).2]
    exact I.others j hj
  · rcases hbuf e he with h | h
    · simp [hb] at h
    · exact Classical.not_not.mp (h y hy)

/-- **The parker's load** keeps the invariant, the worker on its walk from 161 to the futex call. -/
theorem cyc_cut160 (H : CycHyp lib Call Spawn c M0) {S0 S : Sys MachineState DataMem Ent G}
    (I : CycInv lib Call Spawn c M0 S0 S) {t : Thr MachineState} {s : MachineState}
    (ht : S.thr c.i = some t) (htb : t.tb = c.tb) (hm : t.mode = .run)
    (hat : Lift.At (RW c.f.sp) t (S.view (arch lib Call Spawn) c.i) s) (hb : S.buf c.i = []) (hc : c.C160 s) :
    ∃ S', Step (arch lib Call Spawn) c.i S S' ∧ CycInv lib Call Spawn c M0 S0 S' := by
  have hsv : view t.st (S.view (arch lib Call Spawn) c.i) = view s (S.view (arch lib Call Spawn) c.i) := hat.1
  have hfr : ∀ q, InRange (wframe c.f.sp) 80 q →
      (S.view (arch lib Call Spawn) c.i).get? q = s.data.dmem.get? q := fun q hq ↦ (hat.2 q (.inl hq)).symm
  have hpat : PAt c.k c.f 160 (view t.st (S.view (arch lib Call Spawn) c.i)) := hsv ▸ pat_move hc.1 hfr
  obtain ⟨hmap, hw⟩ := pk_view H I.view
  have hs := load160v (Call := Call) (Spawn := Spawn) (tb := c.tb) (Lg := (· = c.g0)) (F := fun q ↦ ¬ c.Wb q)
    H.hT H.hp H.nwF hpat (by rw [hsv]; exact hc.2.2.1) hmap H.nwPk H.apPk (fun q hq hin ↦ hq (.inr hin))
  have hl : ¬ lib t.st.pc := by
    rw [show t.st.pc = _ from hpat.pc]; exact loopOff H.hT H.hp (by decide +kernel) (pos160 H.hp)
  have H2 := Lift.can_step_buf (R := fun d₁ d₂ ↦ d₂ = d₁) (s := view t.st (S.view (arch lib Call Spawn) c.i))
    H.hsys H.hsp ht htb hm ⟨rfl, rfl⟩ I.glib hs
  obtain ⟨t', ht', -, S', hst⟩ := H2.1 (.inl hb)
  rw [ht] at ht'; cases ht'
  have hlib : S'.lib = c.g0 := (Lift.step_lib_nolib H.hsys H.hsp hst ht hl).trans I.glib
  obtain ⟨l, hl', -, ⟨m₁, ⟨h161, h12, h13, hax, hmem⟩, hag₁, heq₁⟩, -, hbuf⟩ := H2.2 S' hst hlib
  have hv' : S'.view (arch lib Call Spawn) c.i = S.view (arch lib Call Spawn) c.i := hag₁.trans hmem
  have hz : Z24 c.f m₁.dmem := by
    rw [show m₁.dmem = _ from hmem]; exact z24_move hfr hc.2.2.2
  have hev := eventually_weaken _ _ c.Tgt _ (fun st ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ .inr (.inr ⟨⟨h1, h2,
      h3.trans (h12.trans (by rw [hsv]; exact hc.2.1)), h4.trans h13, h5, h6⟩, h7, h8.trans h13⟩))
    (wsegT (Call := Call) (Spawn := Spawn) (tb := c.tb) (Lg := (· = c.g0)) (F := fun q ↦ ¬ c.Fr q) H.hT H.hp
      (fun _ hF hq ↦ hF hq) (prun161p H.hp H.nwF h161 hz (by rw [show reg m₁ .r13 = _ from h13]; exact H.alPk)
        (by
          rw [show reg m₁ .rax = _ from hax]
          show BitVec.ofNat 64 (wordOf (S.view (arch lib Call Spawn) c.i) c.pk 4) = _
          rw [hw])))
  refine ⟨S', hst, fun j hj ↦ ?_, hlib, fun e he y hy ↦ ?_, fun q hq ↦ by rw [hv']; exact I.view q hq,
    .walk { t with st := l } ⟨m₁, l.pc⟩ hl' htb hm (Lift.at_end (fun q _ ↦ by rw [show S'.view (arch lib Call Spawn) c.i = m₁.dmem from hag₁]) heq₁) hev⟩
  · rw [(step_others H.hsys H.hsp hst ht hl j hj).1, (step_others H.hsys H.hsp hst ht hl j hj).2]
    exact I.others j hj
  · rcases hbuf e he with h | h
    · simp [hb] at h
    · exact Classical.not_not.mp (h y hy)

/-- **The futex call on `PARKED`**: the worker sleeps, the invariant kept. -/
theorem cyc_sleep (H : CycHyp lib Call Spawn c M0) {S0 S : Sys MachineState DataMem Ent G}
    (I : CycInv lib Call Spawn c M0 S0 S) {t : Thr MachineState} {s : MachineState}
    (ht : S.thr c.i = some t) (htb : t.tb = c.tb) (hm : t.mode = .run)
    (hat : Lift.At (RW c.f.sp) t (S.view (arch lib Call Spawn) c.i) s) (hb : S.buf c.i = []) (hc : c.FutV s) :
    ∃ S', Step (arch lib Call Spawn) c.i S S' ∧ CycInv lib Call Spawn c M0 S0 S' := by
  have hV : S.view (arch lib Call Spawn) c.i = S.mem := by simp [Sys.view, Arch.view, hb]
  have hsv : view t.st S.mem = view s S.mem := hV ▸ hat.1
  have hfr : ∀ q, InRange (wframe c.f.sp) 80 q → S.mem.get? q = s.data.dmem.get? q :=
    fun q hq ↦ hV ▸ (hat.2 q (.inl hq)).symm
  obtain ⟨⟨hcl, hpk, h12, h13, hwa, hz⟩, hcx, hsi⟩ := hc
  have hf : c.FutV (view t.st S.mem) := by
    rw [hsv]
    exact ⟨⟨(pcall_view hcl hpk hfr).1, (pcall_view hcl hpk hfr).2, h12, h13,
      waitArgs_move H.nwF hcl.2.2.1 hfr hwa, z24_move hfr hz⟩, hcx, hsi⟩
  have hreg : ∀ r, reg t.st.data r = reg s.data r := fun r ↦ by
    have := congrArg (fun x : MachineState ↦ reg x.data r) hsv
    exact this
  have hpc : t.st.pc = Kraken.label! "syscall" := congrArg (·.pc) hsv ▸ hcl.1
  have hwait : (arch lib Call Spawn).wait t.st = some (c.pk, 4294967295) := by
    have hdi : reg t.st.data .rdi = 202#64 := (hreg _).trans (BitVec.eq_of_toNat_eq hwa.1)
    have hdx : reg t.st.data .rdx = 137#64 := (hreg _).trans (BitVec.eq_of_toNat_eq hwa.2.1)
    have h8 : reg t.st.data .r8 = 0#64 := (hreg _).trans hwa.2.2.2.1
    simp only [arch]
    split
    · rw [hreg, hreg, hsi, hcx]; rfl
    · rename_i hn; exact absurd ⟨hpc, hdi, .inr hdx, h8⟩ hn
  have hword : (arch lib Call Spawn).word S.mem c.pk = 4294967295 :=
    (pk_view H (fun q hq ↦ mem_off I hb q hq)).2
  refine ⟨_, .sleep ht hm hb hwait hword, fun j hj ↦ ?_, I.glib, fun e he ↦ ?_, fun q hq ↦ ?_,
    .sleep { t with mode := .asleep c.pk } (by simp [Sys.set]) htb rfl (by simp [Sys.set]) hf⟩
  · simp only [Sys.set, hj, ite_false]; exact I.others j hj
  · simp [Sys.set] at he
  · simp only [Sys.view, Sys.set, ite_true, Arch.view, List.flatten_nil, List.foldl_nil]
    exact mem_off I hb q hq

/-- **The worker can always move, keeping the invariant**: a flush if its buffer holds entries, else its step. -/
theorem cyc_next (H : CycHyp lib Call Spawn c M0) {S0 S : Sys MachineState DataMem Ent G}
    (I : CycInv lib Call Spawn c M0 S0 S) :
    ∃ S', (Step (arch lib Call Spawn) c.i S S' ∨ Flush (arch lib Call Spawn) c.i S S') ∧
      CycInv lib Call Spawn c M0 S0 S' := by
  by_cases hb : S.buf c.i = []
  · rcases I.pos with ⟨t, ht, htb, hm, _, hf⟩ | ⟨t, ht, htb, hm, _, hf⟩ | ⟨t, s, ht, htb, hm, hat, hev⟩
    · obtain ⟨S', h, h'⟩ := cyc_spurious I ht htb hm hb hf; exact ⟨S', .inl h, h'⟩
    · obtain ⟨S', h, h'⟩ := cyc_resume H I ht htb hm hb hf; exact ⟨S', .inl h, h'⟩
    · cases hev with
      | done _ hg =>
        rcases hg with hg | hg | hg
        · obtain ⟨S', h, h'⟩ := cyc_cut154 H I ht htb hm hat hb hg; exact ⟨S', .inl h, h'⟩
        · obtain ⟨S', h, h'⟩ := cyc_cut160 H I ht htb hm hat hb hg; exact ⟨S', .inl h, h'⟩
        · obtain ⟨S', h, h'⟩ := cyc_sleep H I ht htb hm hat hb hg; exact ⟨S', .inl h, h'⟩
      | step _ mid hs hrest =>
        obtain ⟨S', h, h'⟩ := cyc_walk H I ht htb hm hat hb hs hrest; exact ⟨S', .inl h, h'⟩
  · exact ⟨_, .inr (.head hb), cyc_flush I hb⟩

/-- **The cycle's run**: from a state of the invariant, the worker alone moves for ever, each state in the
invariant. -/
theorem cyc_run (H : CycHyp lib Call Spawn c M0) {S0 : Sys MachineState DataMem Ent G}
    (I0 : CycInv lib Call Spawn c M0 S0 S0) :
    ∃ r : Run (arch lib Call Spawn), r.s 0 = S0 ∧ (∀ n, r.who n = c.i) ∧
      ∀ n, CycInv lib Call Spawn c M0 S0 (r.s n) := by
  let nxt : {S // CycInv lib Call Spawn c M0 S0 S} → {S // CycInv lib Call Spawn c M0 S0 S} :=
    fun p ↦ ⟨Classical.choose (cyc_next H p.2), (Classical.choose_spec (cyc_next H p.2)).2⟩
  let seq : Nat → {S // CycInv lib Call Spawn c M0 S0 S} := fun n ↦ Nat.rec ⟨S0, I0⟩ (fun _ p ↦ nxt p) n
  exact ⟨⟨fun n ↦ (seq n).1, fun _ ↦ c.i, fun n ↦
      (Classical.choose_spec (cyc_next H (seq n).2)).1.elim .inl fun h ↦ .inr (.inl h)⟩, rfl, fun _ ↦ rfl,
    fun n ↦ (seq n).2⟩

end

end ProverAsm.Threads.Examples
