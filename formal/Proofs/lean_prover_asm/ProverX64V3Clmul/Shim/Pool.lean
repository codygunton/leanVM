module

public import ProverX64V3Clmul.Shim.Absorb
public import ProverX64V3Clmul.Shim.CpuProveSpec
public import ProverAsm.Contract.Prove.DispatchFrame

/-!
# The thread pool from `start`'s return to the call of `cpu::prove`

`cpu::prove` takes the thread pool it dispatches to (`PoolEnv`). `PoolLeft` is what the entry knows of it from
`start`'s return on: some pool, ready or not yet set up, in the memory the end statements let the run write (the
statics' memory `StaticsMem M`, the runtime's or what was unmapped), whose bytes are none of the runtime's, the entry's
objects' nor the blocks' still to give back. The entry's writes until the call, the frame's and the output's words,
keep it (`PoolLeft.keep`), with the runtime and the blocks (`RtPool`, `RtPool.leaf`).

`StartCall` is `start`'s contract at the entry's call, `StartSpec` for `c.SM` with `PoolLeft` at a success. Its
producers: `start`'s proof (its writes in the statics' memory are `KEYS`, `getrandom`'s statics and `g_pow`'s `TABLES`,
none a byte of the pool), and at the entry `StaticsOk`, whose two disjuncts give `PoolLeft`'s memory through
`ready_absorbed` and `init_absorbed` (`Shim/Absorb.lean`).
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement
open ProverAsm.Statement.X64 (StaticsMem)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Prove (PoolEnv)

@[expose] public section

/-- **The thread pool `start` left** in the memory `d`, the runtime at `σ`, the blocks `todo` to give back: a pool `E`
of the dispatcher (its `WORKER_ID` at `cell`, its block of thread-local storage at `tb`, `SCRATCH` at `off`) in the state
`cpu::prove` takes at its call, RSP the frame's base; the pool's memory, the scratches and `IN_TASK` in the memory `M` the
program's statics hold (within `c.SM`), the runtime's or unmapped at the entry (`writes_absorbed`'s premises); the bytes a
dispatch reads or writes none of the runtime's, of the entry's objects or of `todo`. -/
def PoolLeft [Kraken.Labels] (c : Ctx) (cell tb : BitVec 64) (off : Nat) (σ : RtState) (todo : List HeapBlock)
    (d : DataMem) : Prop :=
  ∃ (E : PoolEnv) (M : BitVec 64 → Prop), E.On cell tb off ∧ (∀ p, StaticsMem M p → c.SM p) ∧
    (∀ p, PoolMem E.pool E.wp E.T d p → M p ∨ c.Fresh p) ∧
    (∀ p, InRegions (E.sc.regions E.T) p → M p ∨ c.Fresh p) ∧
    (∀ p, InRange (E.tb + addrOf inTaskDtpoffLabel) 1 p → M p) ∧
    (∀ m : MachineData, m.dmem = d → rspOf m = c.base → E.State c.S σ m) ∧
    ∀ p, E.Bytes d p → ¬ σ.own p ∧ (∀ o ∈ c.objs, ¬ InRange o.1 o.2 p) ∧ ∀ b ∈ todo, ¬ InRange b.1 b.2 p

/-- **The runtime along the entry until `cpu::prove`**: `Rt` with the pool `start` left (`PoolLeft`). -/
def RtPool [Kraken.Labels] (c : Ctx) (cell tb : BitVec 64) (off : Nat) (todo : List HeapBlock) (dh d : DataMem) :
    Prop :=
  ∃ σ, RtNow c σ d ∧ TodoOk c σ todo dh d ∧ PoolLeft c cell tb off σ todo d

/-- The program's and the witness's blocks in `start`'s slot, in the memory `d`. -/
def startBlocks (c : Ctx) (d : DataMem) : List HeapBlock :=
  programBlocks d c.res ++ wBlocks d (fieldOf d c.res 28) (fieldOf d c.res 29) (fieldOf d c.res 27)

/-- **The entry's call of `start`**: `StartPre` with the statics memory `c.SM`, RDI the slot, RSP the frame's base,
memory the entry's outside the stack. -/
def StartCallPre [Host] (c : Ctx) (x : Input) (R : BitVec 64 → Prop) (m : MachineData) : Prop :=
  StartPre c.rt c.S c.SM c.σ₀ x R c.buf c.cap m ∧ reg m .rdi = c.res ∧ rspOf m = c.base ∧
    ∀ p, ¬ InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) p → m.dmem.get? p = c.m0.dmem.get? p

/-- **`start`'s return to the entry**: `StartPostM` with the statics memory `c.SM`, and at a success (the slot's first
word not the failure's niche) the pool it leaves (`PoolLeft`). -/
def StartCallPost [Kraken.Labels] (PR : ProgramRepr) (c : Ctx) (x : Input) (cell tb : BitVec 64) (off : Nat)
    (m m' : MachineData) : Prop :=
  ∃ σ', StartPostAt PR c.rt c.S c.SM c.σ₀ σ' x m m' ∧
    (fieldOf m'.dmem c.res 0 ≠ 2 ^ 64 - 1 → PoolLeft c cell tb off σ' (startBlocks c m'.dmem) m'.dmem)

/-- **`start`'s contract at the entry's call**: `StartSpec` there, with what `cpu::prove` takes of the pool. -/
def StartCall [Host] (PR : ProgramRepr) (c : Ctx) (x : Input) (R : BitVec 64 → Prop) (cell tb : BitVec 64)
    (off : Nat) : Prop :=
  SpecOrAlloc (Kraken.label! startLabel) (StartCallPre c x R) (StartCallPost PR c x cell tb off)

section
variable [Kraken.Labels] {c : Ctx} {cell tb : BitVec 64} {off : Nat} {σ : RtState} {todo todo' : List HeapBlock}
  {dh d d' : DataMem}

theorem RtPool.rt (h : RtPool c cell tb off todo dh d) : Rt c todo dh d :=
  let ⟨σ, hn, ht, _⟩ := h
  ⟨σ, hn, ht⟩

theorem PoolLeft.perm (h : PoolLeft c cell tb off σ todo d) (hp : todo.Perm todo') :
    PoolLeft c cell tb off σ todo' d := by
  obtain ⟨E, M, hon, hM, hpm, hsc, hin, hst, hby⟩ := h
  exact ⟨E, M, hon, hM, hpm, hsc, hin, hst, fun p hb ↦
    ⟨(hby p hb).1, (hby p hb).2.1, fun b hbt ↦ (hby p hb).2.2 b (hp.mem_iff.mpr hbt)⟩⟩

/-- **The pool across the entry's writes**: memory that keeps every byte off the entry's objects, the mapped bytes and
the unmapped ones. -/
theorem PoolLeft.keep (h : PoolLeft c cell tb off σ todo d) (hk : Kept d d')
    (hu : ∀ p, (d.get? p).isNone → (d'.get? p).isNone)
    (hag : ∀ p, (∀ o ∈ c.objs, ¬ InRange o.1 o.2 p) → d'.get? p = d.get? p) : PoolLeft c cell tb off σ todo d' := by
  obtain ⟨E, M, hon, hM, hpm, hsc, hin, hst, hby⟩ := h
  have hs : E.Same d d' := fun q hq ↦ hag q (hby q (.inl hq)).2.1
  refine ⟨E, M, hon, hM, fun p hp ↦ hpm p ((ProverX64V3Clmul.Runtime.poolMem_congr hs.array p).mp hp), hsc, hin,
    fun m hm hr ↦ ?_, fun p hp ↦ hby p ((PoolEnv.bytes_congr hs p).mp hp)⟩
  subst hm
  exact PoolEnv.State.keep (hst { m with dmem := d } rfl hr) hs hk (fun p _ hn ↦ hu p hn) fun _ h ↦ h

end

section
variable [Host] {c : Ctx} {x : Input} {R : BitVec 64 → Prop} {cell tb : BitVec 64} {off : Nat}

/-- A byte of `n` from the frame's offset `o` is a byte of the stack object. -/
theorem stack_of_frame (he : EntryHyp c x R) {o n : Nat} (hon : o + n ≤ frameSize + 8)
    {p : BitVec 64} (h : InRange (c.base + BitVec.ofNat 64 o) n p) :
    InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) p := by
  have := he.rsp
  have hs := stack_toNat he
  have hb := Ctx.base_toNat he
  have hfs : frameSize = 912 := rfl
  have hn : 0 < n := by
    unfold InRange at h
    omega
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

/-- **A leaf keeps the runtime and the pool** (`leaf_rt`, with `PoolLeft`). -/
theorem RtPool.leaf (he : EntryHyp c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 c.k c.m0 frameSize c.Out H A P g st)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt c.k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hlim : limOk A lim = true)
    {todo : List HeapBlock} {dh : DataMem} (h : RtPool c cell tb off todo dh st.data.dmem) :
    RtPool c cell tb off todo dh st1.data.dmem ∧ Kept c.m0.dmem st1.data.dmem ∧
      ∀ a, ¬ InLim (A.envAt c.k g st.data) lim a → st1.data.dmem.get? a = st.data.dmem.get? a := by
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf hw
  have hcalm : CalmDiff c st.data.dmem st1.data.dmem := fun a hne ↦
    (steady_lim he hrs hA.fixed hlim (Classical.byContradiction fun h ↦ hne (hso a h))).calm
  obtain ⟨σ, hn, ht, hp⟩ := h
  refine ⟨⟨σ, hn.frame hk hcalm, ht.frame hcalm, hp.keep hk (fun p hpn ↦ ?_) fun p hpo ↦ ?_⟩,
    hA.kept.trans hk, fun a ha ↦ hso a ha⟩
  · have hnl : ¬ InLim (A.envAt c.k g st.data) lim p := fun h ↦ by
      have := hA.kept p (steady_lim he hrs hA.fixed hlim h).1
      rw [Option.isNone_iff_eq_none.mp hpn] at this
      cases this
    rw [hso p hnl]
    exact hpn
  · refine hso p fun h ↦ ?_
    rcases lim_cases he hrs hA.fixed hlim h with h | h
    · exact hpo _ objs_stack (stack_of_frame he (o := 0) (n := frameSize + 8) (by omega) (by simpa using h))
    · exact hpo (c.outp, 32) (by simp [Ctx.objs]) h

end

end

end ProverX64V3Clmul.Shim
