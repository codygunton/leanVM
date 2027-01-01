module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.StartK.RandomStateDef
public import ProverX64V3Clmul.Shim.StartK.RandomKept
public import ProverX64V3Clmul.Shim.Callees.Frame
public import ProverAsm.Runtime.X64.OutFrame
public import Elf.X64.Sym.Cfg.Rt
public import ProverX64V3Clmul.Shim.Drop.Env
public import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
public import ProverAsm.Heavy
public meta import ProverAsm.Runtime.X64.OutFrame
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RandomRandomState
public import ProverAsm.Runtime.X64.Hrk.Contract

/-!
# `RandomState::new`: `RandomStateSpec`'s return, or a stop of the leaf

`LocalKey<Cell<(u64, u64)>>::with` for `RandomState::new` (`Isa.RandomRandomState`) pushes RBX,
finds the thread's `KEYS` through `__tls_get_addr@PLT` (its `tls_index`'s offset is `0`, so RAX is
the thread's block `tb`, and `KEYS` is at `keysCell tb`), and tests `KEYS`'s state byte (`16`):
drawn, it reads the two keys; else it calls `hashmap_random_keys` (`LeafSpecIn`) and
stores its two words and the state byte `1`. Either way it stores the first key plus one back and
returns the two keys in RAX and RDX.

The cuts (`fsz = 16`: the pushed RBX and the calls' return slot): the entry, `c1` after
`__tls_get_addr` (RAX ghost `20`), `c2` at the state byte's test with `KEYS` region 1 (ghost `21`,
reached from RAX by the two `@DTPOFF` aliases), `cX` at the call of `hashmap_random_keys` (`KEYS`
dropped, its address in RBX, ghost `24`), `c3` after the call (`KEYS` again region 1, RAX and RDX ghosts `22` and `23`).
The outer memory (`KOut`) is `OutFrame.Out` and the regions `keysRegions`, so `KEYS` is a born
region.

`LeafSpecIn` is the premise on the leaf, which may stop. `RandomState::new` returns with the thread's keys drawn (`KeysSet`), or that stop is the run's end
(`randomState_specIn`). The leaf's entry state (`RandomInit`, `hrkWrites` mapped) is proved at the call.
`randomState_cont` is the general form: the leaf with what follows its return (`LeafCont`), as a walk of one given execution needs it.
-/

namespace ProverX64V3Clmul.Shim.StartK.RandomNew

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Isa.RandomRandomState
open ProverAsm.Runtime.X64.OutFrame (Ent NoH rtAt0 stack_ok rtpre_callee rtpre_of_rtAt scratch_out
  scratch_bounds scratch_ret scratchRet_callee not_ent)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub unm_of_kept wfro_of)
open ProverX64V3Clmul.Shim.Callees (inRange_exists' apart_of_disj)
open ProverAsm.Runtime (wordOf_congr)
open ProverAsm.Statement.TranscriptTier (InRegions)

set_option Elab.async false

@[expose] public section

/-! ## The cuts -/

/-- The registers every cut keeps: RSP past the pushed RBX, the other callee-saved ones. -/
def keepR : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var 7), (.r12, .var 12), (.r13, .var 13), (.r14, .var 14),
    (.r15, .var 15)]

/-- The return address and the pushed RBX. -/
def saveW : List Write := [⟨0, 16, 8, .var 16⟩, ⟨0, 8, 8, .var 1⟩]

/-- The entry; the call of `__tls_get_addr` returns to directive 4. -/
abbrev entry : Cut2 := Cut2.entry 16 [] [] [] 4

/-- After `__tls_get_addr`: RAX the thread's block (ghost `20`). -/
def c1 : Cut2 where
  i := 4
  rs := [(17, 24)]
  regs := (.rax, .var 20) :: (.rbx, .var 1) :: keepR
  words := saveW
  dirty := [(0, 0, 16)]

/-- `KEYS`'s address from RAX, `lea KEYS@DTPOFF(%rax)`. -/
abbrev kSym : Sym := .bin .add .W64 (.var 20) (.label keysDtpoffLabel)

/-- At the state byte's test: `KEYS` region 1 (ghost `21`, born), RBX its address, RAX's two
`@DTPOFF` sums its bytes `0` and `16`. -/
def c2 : Cut2 where
  i := 5
  rs := [(17, 24), (21, 24)]
  regs := (.rax, .var 20) :: (.rbx, .ptr 1 0) :: keepR
  words := saveW
  dirty := [(0, 0, 16)]
  born := [1]
  aliases := [(kSym, 1, 0),
    (.bin .add .W64 (.var 20) (.bin .add .W64 (.label keysDtpoffLabel) (.lit 16)), 1, 16)]

/-- At the call of `hashmap_random_keys` (`.LBB4_2`): `KEYS`'s address in RBX (ghost `24`); the
call returns to directive 17. -/
def cX : Cut2 where
  i := 15
  rs := [(17, 24)]
  regs := (.rbx, .var 24) :: keepR
  words := saveW
  dirty := [(0, 0, 16)]
  ret := 17

/-- After `hashmap_random_keys`: its words in RAX and RDX (ghosts `22`, `23`), `KEYS` region 1 again
(ghost `21`, born, dirty). -/
def c3 : Cut2 where
  i := 17
  rs := [(17, 24), (21, 24)]
  regs := (.rax, .var 22) :: (.rdx, .var 23) :: (.rbx, .ptr 1 0) :: keepR
  words := saveW
  dirty := [(0, 0, 16), (1, 0, 24)]
  born := [1]

sym_walk wEntry := run code (jumpTable code) [] entry.i entry.S
sym_walk wC1 := run code (jumpTable code) [5] c1.i c1.S
sym_walk wC2 := run code (jumpTable code) [15] c2.i c2.S
sym_walk wCX := run code (jumpTable code) [] cX.i cX.S
sym_walk wC3 := run code (jumpTable code) [] c3.i c3.S

/-! ## The facts the cuts carry -/

/-- **The function's outer memory**: `OutFrame.Out` (the runtime's memory at the entry, the stack
below the frame) and the regions `KEYS` and `hashmap_random_keys`' statics (`keysRegions`). -/
def KOut [Kraken.Labels] (σ0 : RtState) (S : Nat) (tb : BitVec 64) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  ProverAsm.Runtime.X64.OutFrame.Out σ0 S 16 m0 a ∨ InRegions (keysRegions tb) a

/-- `RandomStateSpec`'s precondition. -/
structure Pre [Host] (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64)
    (σ0 : RtState) (m0 : MachineData) : Prop where
  df : CallRule m0
  rt : RtPre rt S σ0 m0
  keys : KeysPre SM tb σ0 m0 S

/-- **The runtime since the entry** in `d`: DF clear, the hole left alone, the runtime at some `σ1`
with the entry's live blocks. -/
def RtK [Host] (rt : Runtime) (σ0 : RtState) (m0 d : MachineData) : Prop :=
  d.df = false ∧ HoleKept m0 d ∧ ∃ σ1, X64.OutFrame.RtAt rt σ0 m0 σ1 d ∧ σ1.live = σ0.live

/-- **The statics and what is only read are as at the entry** in `d`: `KEYS`, `hrkWrites` and `hrkReads`. -/
def Kp [Host] (tb : BitVec 64) (m0 d : MachineData) : Prop :=
  ∀ a, InRegions (keysRegions tb) a ∨ InRegions hrkReads a → d.dmem.get? a = m0.dmem.get? a

/-- At `c1`: RAX's ghost the thread's block. -/
def P1 [Host] (rt : Runtime) (σ0 : RtState) (tb : BitVec 64) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RtK rt σ0 m0 d ∧ g 20 = tb ∧ Kp tb m0 d

/-- At `c2`: `KEYS`'s ghost its address. -/
def P2 [Host] (rt : Runtime) (σ0 : RtState) (tb : BitVec 64) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RtK rt σ0 m0 d ∧ g 21 = keysCell tb ∧ Kp tb m0 d

/-- At `cX`: RBX's ghost `KEYS`'s address; the keys were not drawn at the entry. -/
def PX [Host] (rt : Runtime) (σ0 : RtState) (tb : BitVec 64) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RtK rt σ0 m0 d ∧ g 24 = keysCell tb ∧ Kp tb m0 d ∧ ¬KeysDrawn tb m0.dmem

/-- At `c3`: `KEYS`'s ghost its address; the statics valid again; `OS_FUNCTIONS` as at the entry or std's table. -/
def P3 [Host] (rt : Runtime) (σ0 : RtState) (tb : BitVec 64) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RtK rt σ0 m0 d ∧ g 21 = keysCell tb ∧ RandomStatics d.dmem ∧ ¬KeysDrawn tb m0.dmem ∧ ProverAsm.Runtime.Hrk.OsStep m0.dmem d.dmem

/-- **The leaf's contract with stops in `Stp`**: from its entry state (`RandomInit`), `hrkWrites` data
memory, it returns, RAX and RDX any two words; memory changed only in the runtime's memory, the scratch stack and
`hrkWrites`, the runtime given nothing, its live blocks and the hole as before, the statics valid for the next call,
`OS_FUNCTIONS` as it was or the address of std's table; or it
is at a stop entry in a state of `Stp`. `Pm` tells whether the entry also has the image's bytes of the path's constant
(`PathMaskAt`): the cause of a stop needs them, the two addresses do not. -/
def LeafSpecIn [Host] (Stp : MachineState → Prop) (Pm : Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOrStopIn Stp (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel)
    (fun m ↦ (RtPre rt S σ m ∧ CallRule m ∧ RandomInit S σ m ∧ ∀ r ∈ hrkWrites, Mapped m.dmem r.1 r.2) ∧
      (Pm → ProverAsm.Runtime.Hrk.PathMaskAt m.dmem))
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (InRegions hrkWrites) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
      HoleKept m m' ∧ RandomStatics m'.dmem) ∧ m'.df = false ∧ ProverAsm.Runtime.Hrk.OsStep m.dmem m'.dmem)

/-- **The leaf's contract with stops in `Stp`**: from its entry state (`RandomInit`), `hrkWrites` data
memory, it returns, RAX and RDX any two words; memory changed only in the runtime's memory, the scratch stack and
`hrkWrites`, the runtime given nothing, its live blocks and the hole as before, the statics valid for the next call,
`OS_FUNCTIONS` as it was or the address of std's table; or it
ends in `Stp`, any set of states. `Pm` tells whether the entry also has the image's bytes of the path's constant
(`PathMaskAt`): the cause of a stop needs them, the two addresses do not. -/
def LeafSpecOr [Host] (Stp : MachineState → Prop) (Pm : Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, SpecOr Stp (Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel)
    (fun m ↦ (RtPre rt S σ m ∧ CallRule m ∧ RandomInit S σ m ∧ ∀ r ∈ hrkWrites, Mapped m.dmem r.1 r.2) ∧
      (Pm → ProverAsm.Runtime.Hrk.PathMaskAt m.dmem))
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (InRegions hrkWrites) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
      HoleKept m m' ∧ RandomStatics m'.dmem) ∧ m'.df = false ∧ ProverAsm.Runtime.Hrk.OsStep m.dmem m'.dmem)

/-- **`hashmap_random_keys` with what follows its return**, for the ends `Q`: from its entry the run comes to `Q`, if it does so from each return with `LeafSpecOr`'s postcondition. -/
def LeafCont [Host] (Q : MachineState → Prop) (Pm : Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ m, ((RtPre rt S σ m ∧ CallRule m ∧ RandomInit S σ m ∧ ∀ r ∈ hrkWrites, Mapped m.dmem r.1 r.2) ∧ (Pm → ProverAsm.Runtime.Hrk.PathMaskAt m.dmem)) →
    (∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → ((∃ σ', RtPost rt S σ σ' (InRegions hrkWrites) m r.data ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
      HoleKept m r.data ∧ RandomStatics r.data.dmem) ∧ r.data.df = false ∧ ProverAsm.Runtime.Hrk.OsStep m.dmem r.data.dmem) → Eventually (step1 Host.exe) Q r) →
      Eventually (step1 Host.exe) Q ⟨m, Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel⟩

/-- `RandomStateSpec`'s postcondition. -/
def Post [Host] (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) (σ : RtState)
    (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun a ↦ SM a ∧ InRegions (keysRegions tb) a) m m' ∧
    NoGift σ σ' m ∧
    σ'.live = σ.live ∧ HoleKept m m' ∧ RandomStatics m'.dmem ∧
    (KeysDrawn tb m.dmem → KeysDrawn tb m'.dmem ∧ AgreeOn m.dmem m'.dmem hrkWrites) ∧
    ∀ σs stk objs, StartStatics σs m.dmem stk objs → StartStatics σs m'.dmem stk objs

/-- **What the return has beside `RandomStateSpec`'s postcondition**: the thread's keys are drawn, after a first call too, and
`OS_FUNCTIONS` is as it was or holds the address of std's table. -/
def KeysSet [Kraken.Labels] (tb : BitVec 64) (d d' : DataMem) : Prop :=
  KeysDrawn tb d' ∧ ProverAsm.Runtime.Hrk.OsStep d d'

/-- The function's return, its contract's. -/
def Done [Host] (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) (σ0 : RtState) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Post rt S SM tb σ0 m0 st.data ∧ KeysSet tb m0.dmem st.data.dmem

/-- The ranges a walk writes: the frame's first 16 bytes (region 0), `KEYS` (region 1). -/
def okk (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ 16)) || (q.1 == 1 && decide (q.2.2 ≤ 24))

end

/-! ## Addresses -/

section
variable [Host] {rt : Runtime} {S : Nat} {SM : BitVec 64 → Prop} {tb : BitVec 64} {σ0 : RtState}
  {m0 : MachineData}

public section

/-- `KEYS`'s bytes: data memory, not wrapping, apart from the GOT slots, each in `SM`, off the
stack, not the runtime's. -/
theorem keys_ok (F : Pre rt S SM tb σ0 m0) :
    Mapped m0.dmem (keysCell tb) 24 ∧ NoWrap (keysCell tb) 24 ∧ GotApart (keysCell tb) 24 ∧
      ∀ i < 24, SM (keysCell tb + BitVec.ofNat 64 i) ∧
        ¬scratchRet m0 S (keysCell tb + BitVec.ofNat 64 i) ∧ ¬σ0.own (keysCell tb + BitVec.ofNat 64 i) :=
  F.keys.2.2.2.1 (keysCell tb, 24) List.mem_cons_self

/-- A byte of `keysRegions` is off the stack. -/
theorem keysRegions_off (F : Pre rt S SM tb σ0 m0) {a : BitVec 64}
    (h : InRegions (keysRegions tb) a) : ¬scratchRet m0 S a ∧ SM a ∧ ¬σ0.own a := by
  obtain ⟨r, hr, ha⟩ := h
  obtain ⟨-, hnw, -, hb⟩ := F.keys.2.2.2.1 r hr
  obtain ⟨j, hj, rfl⟩ := inRange_exists' hnw ha
  exact ⟨(hb j hj).2.1, (hb j hj).1, (hb j hj).2.2⟩

/-- `hashmap_random_keys`' entry facts, at this function's entry. -/
theorem Pre.init (F : Pre rt S SM tb σ0 m0) : RandomInit S σ0 m0 := F.keys.2.2.2.2.2.2.1

/-- The statics' bytes and what is only read: data memory, off the stack, none of the runtime's. -/
theorem reads_ok (F : Pre rt S SM tb σ0 m0) {a : BitVec 64}
    (h : InRegions (keysRegions tb) a ∨ InRegions hrkReads a) :
    (m0.dmem.get? a).isSome ∧ ¬scratchRet m0 S a ∧ ¬σ0.own a := by
  rcases h with ⟨r, hr, ha⟩ | ⟨r, hr, ha⟩
  · obtain ⟨hmap, hnw, -, hb⟩ := F.keys.2.2.2.1 r hr
    obtain ⟨j, hj, rfl⟩ := inRange_exists' hnw ha
    exact ⟨hmap j hj, (hb j hj).2.1, (hb j hj).2.2⟩
  · obtain ⟨hnw, hb⟩ := F.init.2.2.2.2.2.2.1 r (List.mem_append_right _ hr)
    obtain ⟨j, hj, rfl⟩ := inRange_exists' hnw ha
    exact ⟨randomInit_mapped F.init r hr j hj, (hb j hj).1, (hb j hj).2⟩

/-- A byte of `hrkRegions` is one of `reads_ok`'s. -/
theorem hrk_reads {a : BitVec 64} (h : InRegions hrkRegions a) :
    InRegions (keysRegions tb) a ∨ InRegions hrkReads a := by
  obtain ⟨r, hr, ha⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · exact .inl ⟨r, List.mem_cons_of_mem _ hr, ha⟩
  · exact .inr ⟨r, hr, ha⟩

/-- **A frame byte is no outer memory.** -/
theorem frame_not_out (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 16 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    ¬KOut σ0 S tb m0 a := by
  obtain ⟨hS0, hS1, -⟩ := F.rt.1
  have hsr : scratchRet m0 S a := by
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  rintro (h | h)
  · rcases h with h | h
    · exact (stack_ok F.rt (a := a) (by omega) h2).2 h
    · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
      omega
  · exact (keysRegions_off F h).1 hsr

/-- A byte of `KEYS` is the function's (`Ent`), in `SM`, not a GOT slot's. -/
theorem keys_ent (F : Pre rt S SM tb σ0 m0) {a : BitVec 64} (h : InRange (keysCell tb) 24 a) :
    Ent σ0 S 16 m0 a ∧ SM a ∧ InRegions (keysRegions tb) a ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := by
  obtain ⟨hmap, hnw, hga, hb⟩ := keys_ok F
  obtain ⟨hS0, hS1, -⟩ := F.rt.1
  refine ⟨?_, ?_, ⟨_, List.mem_cons_self, h⟩, fun l hl i hi e ↦ hga l hl i hi (e ▸ h)⟩
  · obtain ⟨j, hj, rfl⟩ := inRange_exists' hnw h
    refine ⟨hmap j hj, fun ho ↦ ?_⟩
    rcases ho with ho | ho
    · exact (hb j hj).2.2 ho
    · refine (hb j hj).2.1 ?_
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at ho ⊢
      omega
  · obtain ⟨j, hj, rfl⟩ := inRange_exists' hnw h
    exact (hb j hj).1

/-- A byte of the frame's first 16 bytes is the function's (`Ent`), on the scratch stack, not a GOT
slot's. -/
theorem low_ent (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 16 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat) :
    Ent σ0 S 16 m0 a ∧ scratch m0 S a ∧ scratchRet m0 S a ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := by
  obtain ⟨hS0, hS1, -⟩ := F.rt.1
  have hsr : scratchRet m0 S a := by
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  obtain ⟨hm, ho⟩ := stack_ok F.rt (a := a) (by omega) (by omega)
  refine ⟨⟨hm, fun h ↦ (frame_not_out F hS (a := a) h1 (by omega)) (.inl h)⟩, ?_, hsr,
    fun l hl i hi e ↦ F.rt.2.2.2.2.2 l hl i hi (e ▸ hsr)⟩
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A byte a walk wrote**, in an environment whose regions are the frame and possibly `KEYS`,
within `okk`: in the frame's first 16 bytes, or in `KEYS`. -/
theorem inLim_k (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) {env : Env}
    (he : ∀ r b n, env.regions[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 16 ∧ n = 24) ∨ (r = 1 ∧ b = keysCell tb ∧ n = 24))
    {L : List (Nat × Nat × Nat)} (hL : L.all okk = true) {a : BitVec 64} (h : InLim env L a) :
    ((rspOf m0).toNat - 16 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) ∨ InRange (keysCell tb) 24 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  obtain ⟨hS0, -, -⟩ := F.rt.1
  have hnw := (keys_ok F).2.1
  rcases he _ _ _ hb with ⟨hr, rfl, rfl⟩ | ⟨hr, rfl, rfl⟩
  · simp only [okk, hr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    rw [rsp_sub (by omega)] at h1 h2
    exact .inl ⟨by omega, by omega⟩
  · simp only [okk, hr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    exact .inr ((ProverAsm.Runtime.inRange_nat hnw).mpr ⟨by omega, by omega⟩)

/-- **A byte a walk wrote** in an environment whose only region is the frame, within `okk`: in the
frame's first 16 bytes. -/
theorem inLim_low (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) {env : Env}
    (he : ∀ r b n, env.regions[r]? = some (b, n) →
      r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 16 ∧ n = 24)
    {L : List (Nat × Nat × Nat)} (hL : L.all okk = true) {a : BitVec 64} (h : InLim env L a) :
    (rspOf m0).toNat - 16 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  obtain ⟨hS0, -, -⟩ := F.rt.1
  obtain ⟨hr, rfl, rfl⟩ := he _ _ _ hb
  simp only [okk, hr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [rsp_sub (by omega)] at h1 h2
  exact ⟨by omega, by omega⟩

/-- A byte a walk wrote (within `okk`) is no byte of `hashmap_random_keys`' regions. -/
theorem hrk_off (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) {env : Env}
    (he : ∀ r b n, env.regions[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 16 ∧ n = 24) ∨ (r = 1 ∧ b = keysCell tb ∧ n = 24))
    {L : List (Nat × Nat × Nat)} (hL : L.all okk = true) {a : BitVec 64} (h : InLim env L a) :
    ¬InRegions hrkRegions a := fun hr ↦ by
  rcases inLim_k F hS he hL h with ⟨h1, h2⟩ | h
  · exact (reads_ok F (hrk_reads hr)).2.1 (low_ent F hS h1 h2).2.2.1
  · exact F.keys.2.2.2.2.2.2.2 a h hr

/-- A byte of the frame's first 16 bytes, written by a walk, is on the stack. -/
theorem inLim_fr (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) {env : Env}
    (he : ∀ r b n, env.regions[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 16 ∧ n = 24) ∨ (r = 1 ∧ b = keysCell tb ∧ n = 24))
    {a : BitVec 64} (h : InLim env [(0, 0, 16)] a) : scratchRet m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  obtain ⟨hS0, -, -⟩ := F.rt.1
  rcases he _ _ _ hb with ⟨-, rfl, rfl⟩ | ⟨h, -, -⟩
  · simp only at h1 h2
    rw [rsp_sub (by omega)] at h1 h2
    exact (low_ent F hS (by omega) (by omega)).2.2.1
  · exact absurd h (by decide)

/-- A byte of the frame is on the call's stack. -/
theorem frame_sr (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 16) 24 a) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1, -⟩ := F.rt.1
  rw [inRange_iff (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)] at h
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- The frame does not wrap. -/
theorem frame_nw (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) :
    NoWrap (rspOf m0 - BitVec.ofNat 64 16) 24 := by
  obtain ⟨hS0, hS1, -⟩ := F.rt.1
  unfold NoWrap
  rw [rsp_sub (by omega)]
  omega

/-- `KEYS` is apart from the frame: its bytes are off the stack. -/
theorem keys_apart_frame (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) :
    Apart (keysCell tb) 24 (rspOf m0 - BitVec.ofNat 64 16) 24 :=
  apart_of_disj (frame_nw F hS) (by decide) (by decide) fun i hi h ↦
    ((keys_ok F).2.2.2 i hi).2.1 (frame_sr F hS h)

/-- Byte `i` of the frame. -/
theorem frame_toNat (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) {i : Nat} (hi : i < 24) :
    (rspOf m0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 16 + i := by
  obtain ⟨hS0, hS1, -⟩ := F.rt.1
  rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]

/-- A byte a walk wrote (`inLim_k`'s cases) is the function's, data memory at the entry, not a GOT
slot's, and on the scratch stack or in `KEYS`. -/
theorem wr_ok (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) {a : BitVec 64}
    (h : ((rspOf m0).toNat - 16 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat) ∨ InRange (keysCell tb) 24 a) :
    Ent σ0 S 16 m0 a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a) ∧
      (scratch m0 S a ∨ (SM a ∧ InRegions (keysRegions tb) a)) := by
  rcases h with ⟨h1, h2⟩ | h
  · obtain ⟨he, hs, -, hg⟩ := low_ent F hS h1 h2
    exact ⟨he, hg, .inl hs⟩
  · obtain ⟨he, hsm, hr, hg⟩ := keys_ent F h
    exact ⟨he, hg, .inr ⟨hsm, hr⟩⟩

/-- The regions of the cuts: the frame, and `KEYS` at `c2` and `c3`. -/
theorem regs_he {rs : List (BitVec 64 × Nat)}
    (h : rs = [(rspOf m0 - BitVec.ofNat 64 16, 24)] ∨
      rs = [(rspOf m0 - BitVec.ofNat 64 16, 24), (keysCell tb, 24)]) :
    ∀ r b n, rs[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 16 ∧ n = 24) ∨ (r = 1 ∧ b = keysCell tb ∧ n = 24) := by
  intro r b n hr
  rcases h with rfl | rfl <;> rcases r with _ | _ | r <;> simp at hr <;>
    obtain ⟨rfl, rfl⟩ := hr <;> simp

/-- **A frame byte or a `KEYS` byte, region `r` of a cut**, is no byte of the runtime's memory, of a
callee's scratch stack (entered 16 bytes below the entry's RSP) or of `hashmap_random_keys`' statics unless
it is `KEYS`'s. -/
theorem reg_apart (F : Pre rt S SM tb σ0 m0) {Sr : Nat} (hS : Sr + 16 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 16) {σ1 : RtState}
    (hown : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a) {b : BitVec 64} {n i : Nat}
    (hb : (b = rspOf m0 - BitVec.ofNat 64 16 ∧ n = 24) ∨ (b = keysCell tb ∧ n = 24)) (hi : i < n) :
    ¬σ1.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d Sr (b + BitVec.ofNat 64 i) ∧
      (b = rspOf m0 - BitVec.ofNat 64 16 →
        ¬∃ r ∈ hrkWrites, InRange r.1 r.2 (b + BitVec.ofNat 64 i)) ∧
      (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨hS0, hS1, -⟩ := F.rt.1
  have hmo : ∀ a, (m0.dmem.get? a).isSome → ¬σ0.own a → ¬σ1.own a := fun a hm ho h1 ↦ by
    rcases hown a h1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ht : (rspOf m0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 16 + i := by
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
    obtain ⟨hm, ho⟩ := stack_ok F.rt (a := rspOf m0 - BitVec.ofNat 64 16 + BitVec.ofNat 64 i)
      (by omega) (by omega)
    refine ⟨hmo _ hm ho, fun h ↦ ?_, fun _ ⟨r, hr, h⟩ ↦ ?_, hm⟩
    · have := scratch_bounds F.rt hS hd h
      omega
    · refine (keysRegions_off F ⟨r, List.mem_cons_of_mem _ hr, h⟩).1 ?_
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ht]
      omega
  · obtain ⟨hmap, hnw, -, hk⟩ := keys_ok F
    refine ⟨hmo _ (hmap i hi) (hk i hi).2.2, fun h ↦ (hk i hi).2.1 (scratch_ret F.rt hS hd h),
      fun e ↦ absurd ?_ (hk 0 (by omega)).2.1, hmap i hi⟩
    rw [e, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, rsp_sub (by omega)]
    omega

/-! ## The calls -/

/-- **A call's effect from its `RtPost`**, the runtime at `σ1` at the call, given `G`. -/
theorem effK {Sr : Nat} {σ1 σ' : RtState} {G : BitVec 64 → Prop} {d1 d2 : MachineData} {E : Env} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} (hpost : RtPost rt Sr σ1 σ' G d1 d2)
    (hk1 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hown : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a)
    (hscr : ∀ a, scratch d1 Sr a → KOut σ0 S tb m0 a) (hG : ∀ a, G a → KOut σ0 S tb m0 a)
    (hmp : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ1.own (b + BitVec.ofNat 64 i) ∨ scratch d1 Sr (b + BitVec.ofNat 64 i) ∨
        G (b + BitVec.ofNat 64 i))) :
    CallEff E (KOut σ0 S tb m0) m0 B g' p []
      (fun a ↦ σ1.own a ∨ scratch d1 Sr a ∨ G a ∨ (d1.dmem.get? a).isNone) d1 d2 (rtRel σ0.own) where
  frame := hpost.2.2.2.1.mono fun _ h ↦ .inr (.inl h)
  rc a h := by
    rcases h with h | h | h | h
    · exact (hown a h).imp (fun h ↦ .inl (.inl h)) id
    · exact .inl (hscr a h)
    · exact .inl (hG a h)
    · exact (hk1.isNoneRt h).imp (fun h ↦ .inl (.inl h)) id
  apart r b n hr i hi h := by
    rcases h with h | h | h | h
    · exact hap r b n hr i hi (.inl h)
    · exact hap r b n hr i hi (.inr (.inl h))
    · exact hap r b n hr i hi (.inr (.inr h))
    · have := hmp r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.keep.map_rt fun a ha ↦ ⟨.inl ha, hown a ha⟩
  saved := hpost.1.1

/-- `__tls_get_addr`'s contract at its procedure linkage table entry, the hole kept. -/
theorem tlsPlt {Sr : Nat} (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (σ : RtState) :
    Spec (Kraken.label! "__tls_get_addr@PLT")
      (fun m ↦ RtPre rt Sr σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧
        CallRule m)
      (fun m m' ↦ (∃ σ', RtPost rt Sr σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
        reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ HoleKept m m') ∧
        m'.df = false) :=
  ProverX64V3Clmul.Runtime.Spec.plt hplt (by decide) (htls σ) fun _ h ↦ h.1

/-! ## The walks -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 16 []

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 16 := by
  rw [g0, entryG_low (by decide)]
  rfl

/-- A cut's frame base, from the entry's RSP. -/
theorem base17 {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (KOut σ0 S tb m0) NoH c P g st (rtRel σ0.own)) : g 17 = rspOf m0 - BitVec.ofNat 64 16 := by
  rw [← hA.fixed.base]
  bv_omega

/-- **The entry**: the walk to the call of `__tls_get_addr`, its contract, then `c1` with RAX the
thread's block. -/
theorem entry_step {k St : Nat} (hp : Placed code k) (htls : TlsGetAddrSpec rt St tb)
    (hplt : PltJmp "__tls_get_addr") (hSt : St + 16 ≤ S) (F : Pre rt S SM tb σ0 m0) :
    Eventually (step1 Host.exe)
      (fun st ↦ ∃ g, At2 k m0 16 (KOut σ0 S tb m0) NoH c1 (P1 rt σ0 tb m0) g st (rtRel σ0.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hS : 16 ≤ S := by omega
  obtain ⟨hS0, hS1, -⟩ := F.rt.1
  have KP := F.keys
  have hreg : (entry.envAt k (g0 m0) m0).regions = [(rspOf m0 - BitVec.ofNat 64 16, 24)] := by
    show [(g0 m0 17, 24)] = _
    rw [g0_17]
  have he : ∀ r b n, (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) →
      r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 16 ∧ n = 24 := fun r b n hr ↦ by
    rw [hreg] at hr
    rcases r with _ | r <;> simp at hr
    obtain ⟨rfl, rfl⟩ := hr
    simp
  have hfnw : NoWrap (rspOf m0 - BitVec.ofNat 64 16) 24 := by
    unfold NoWrap
    rw [rsp_sub (by omega)]
    omega
  have hfm : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 16) 24 := fun i hi ↦
    (stack_ok F.rt (by rw [frame_toNat F hS hi]; omega) (by rw [frame_toNat F hS hi]; omega)).1
  have hwf : (entry.envAt k (g0 m0) m0).WFRo := by
    refine wfro_of ?_ ?_ ?_ <;> rw [hreg]
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact hfnw
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact hfm
    · exact List.pairwise_singleton _ _
  have hA : At2 k m0 16 (KOut σ0 S tb m0) NoH entry (fun _ d ↦ d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ (rtRel σ0.own) :=
    (At2.entry2 hwf (fun w hw ↦ by cases hw) (fun r b n hr i hi ↦ by
      obtain ⟨-, rfl, rfl⟩ := he r b n hr
      exact frame_not_out F hS (by rw [frame_toNat F hS hi]; omega)
        (by rw [frame_toNat F hS hi]; omega)) F.df.df).toRel
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 16 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (n := 24) (by rw [hreg]; rfl)]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = addrOf keysTlsIndexLabel :=
    hm.regs .rdi (.label keysTlsIndexLabel) rfl
  have hk0 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := Kept.toRel hk0
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 16)]) (by decide +kernel)
  have hW1 : ∀ a, InLim (entry.envAt k (g0 m0) m0) [(0, 0, 16)] a →
      Ent σ0 S 16 m0 a ∧ scratch m0 S a ∧ scratchRet m0 S a ∧
        ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := fun a h ↦ by
    have := inLim_low F hS he (by decide) h
    exact low_ent F hS this.1 this.2
  have hinv : rt.Inv σ0 st1.data.dmem :=
    rt.inv_frame σ0 _ _ F.rt.2.1 fun a ha ↦ hso1 a fun h ↦ (hW1 a h).1.2 (.inl ha)
  have hgs : GotSlots σ0 st1.data.dmem :=
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside F.rt.2.2.2.2.1 hso1
      fun l hl i hi h ↦ (hW1 _ h).2.2.2 l hl i hi rfl
  have hrt1 : RtPre rt St σ0 st1.data := rtpre_callee F.rt hSt hrsp hk1 hinv hgs
  -- The `tls_index`'s offset word, as at the entry: `0`.
  have hoff : wordOf st1.data.dmem (addrOf keysTlsIndexLabel + 8#64) 8 = 0 := by
    rw [← KP.1.2.1.2]
    refine (ProverX64V3Clmul.Shim.Drop.wordOf_eq_of fun i hi ↦ ?_).symm
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hso1 _ fun h ↦ KP.2.2.1 (8 + i) (by omega) (hW1 _ h).2.2.1).symm
  refine Eventually.mono (At2.call hA hm hpc (tlsPlt htls hplt σ0)
    ⟨hrt1, by rw [hrdi]; exact fun i hi ↦ hk0 _ (KP.1.1 i hi), by rw [hrdi]; exact KP.2.1,
      by call_rule hm.df.trans hA.p⟩ rfl (B := c1) (σ := []) (res := [(.rax, 20)]) (resM := []) (p := 1)
    (lim := [(0, 0, 16)]) (clim := []) (cp := [])
    (Rc := fun a ↦ σ0.own a ∨ scratch st1.data St a ∨ (fun _ ↦ False) a ∨
      (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h ↦ ⟨_, h⟩
  intro st2 ⟨⟨σ', hpost, hlive, hrax, hhole⟩, hdf2⟩
  refine ⟨effK hpost hk1 (fun a h ↦ .inl h)
      (fun a h ↦ .inl (scratch_out F.rt hSt hrsp h)) (fun _ h ↦ h.elim)
      (fun r b n hr i hi ↦ hk0 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h ↦ ?_),
    (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq),
    (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) (h.elim id False.elim)), ?_⟩
  · obtain ⟨-, rfl, rfl⟩ := he r b n hr
    obtain ⟨h1, h2, -, -⟩ := reg_apart F hSt hrsp (σ1 := σ0) (fun a h ↦ .inl h)
      (.inl ⟨rfl, rfl⟩) hi
    rcases h with h | h | h
    · exact h1 h
    · exact h2 h
    · exact h
  · have hhole1 : HoleKept m0 st1.data := HoleKept.of_sameOutside hso1 fun a h ↦ (hW1 a h).1.1
    refine ⟨⟨hdf2, hhole1.trans hhole, σ',
      ⟨hpost.2.1, hpost.2.2.1, hpost.tail, fun a ha ↦ ?_⟩, hlive⟩, ?_, fun a ha ↦ ?_⟩
    · rcases hpost.2.2.2.2.1 a ha with h | h | h
      · exact .inl h
      · exact hk1.isNoneRt h
      · exact h.elim
    · show gC [] [(.rax, 20)] [] _ st2.data 20 = tb
      simp only [gC, List.find?, beq_self_eq_true]
      rw [show st2.data.regs.get64 .rax = reg st2.data .rax from rfl, hrax, hrdi, hoff]
      exact BitVec.add_zero _
    · obtain ⟨hmp, hns, hno⟩ := reads_ok F ha
      refine (hpost.2.2.2.1 a fun h ↦ ?_).trans (hso1 a fun h ↦ hns (hW1 a h).2.2.1)
      rcases h with h | h | h | h
      · exact hno h
      · exact hns (scratch_ret F.rt hSt hrsp h)
      · exact h
      · have := hk0 a hmp
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this

/-- What a byte that may have changed since the entry is: `KEYS` or `hashmap_random_keys`' statics, the
runtime's memory at the entry, the scratch stack, or not data memory then. -/
abbrev Chg (S : Nat) (tb : BitVec 64) (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRegions (keysRegions tb) a ∨ σ0.own a ∨ scratch m0 S a ∨ (m0.dmem.get? a).isNone

/-- The outer memory is `Chg`. -/
theorem chg_of_out (hS : 16 ≤ S) {a : BitVec 64}
    (h : KOut σ0 S tb m0 a) : Chg S tb σ0 m0 a := by
  rcases h with (h | h) | h
  · exact .inr (.inl h)
  · refine .inr (.inr (.inl ?_))
    unfold scratch
    unfold InRange at h ⊢
    omega
  · exact .inl h

/-- **A `ret` leaf** from a cut whose regions are the frame and possibly `KEYS`, its writes there:
the contract's return. -/
theorem ret_done {k : Nat} (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 16 (KOut σ0 S tb m0) NoH c P g st (rtRel σ0.own)) (hP : RtK rt σ0 m0 st.data)
    (he : ∀ r b n, (c.envAt k g st.data).regions[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 16 ∧ n = 24) ∨ (r = 1 ∧ b = keysCell tb ∧ n = 24))
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk 16 c.toCut S' (.var 16) lim = true) (hL : (c.dirty ++ lim).all okk = true)
    (hX : RandomStatics st'.data.dmem ∧ (KeysDrawn tb m0.dmem →
      KeysDrawn tb st'.data.dmem ∧ AgreeOn m0.dmem st'.data.dmem hrkWrites)) (hK : KeysSet tb m0.dmem st'.data.dmem) :
    Done rt S SM tb σ0 m0 st' := by
  obtain ⟨h1, h2, hsv, hso⟩ := hA.exit hm hpc hok
  obtain ⟨hdf, hhole, σ1, hrt, hlive⟩ := hP
  have hwl : writesWithin S' lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hlimq : lim.all okk = true := by
    rw [List.all_eq_true] at hL ⊢
    exact fun q hq ↦ hL q (List.mem_append_right _ hq)
  have hso' := hm.sameOutside_within hA.wf hwl
  have hW : ∀ {L : List (Nat × Nat × Nat)}, L.all okk = true → ∀ a,
      InLim (c.envAt k g st.data) L a →
      Ent σ0 S 16 m0 a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a) ∧
        (scratch m0 S a ∨ (SM a ∧ InRegions (keysRegions tb) a)) :=
    fun hL' a h ↦ wr_ok F hS (inLim_k F hS he hL' h)
  have hrt' := ProverAsm.Runtime.X64.OutFrame.RtAt.frame hrt hso' (hm.kept_ro hA.wf)
    (fun a h ↦ (hW hlimq a h).1) (fun l hl i hi h ↦ (hW hlimq _ h).2.1 l hl i hi rfl)
  have hchg : ∀ a, ¬Chg S tb σ0 m0 a → st'.data.dmem.get? a = m0.dmem.get? a := fun a ha ↦
    (hso a fun h ↦ ha (by
      rcases h with h | h | h | h
      · rcases (hW hL a h).2.2 with h | ⟨-, h⟩
        · exact .inr (.inr (.inl h))
        · exact .inl h
      · exact h.elim
      · exact chg_of_out hS h
      · exact .inr (.inr (.inr h))))
  refine ⟨h1, h2, ?_, hK⟩
  refine ⟨hm.df.trans hdf, σ1, ⟨rtPost_saved hsv fun _ h ↦ h, hrt'.1, hrt'.2.1, fun a ha ↦ ?_,
      fun p hp ↦ (hrt'.2.2.2 p hp).elim .inl fun h ↦ .inr (.inl h), hrt'.2.2.1⟩,
    fun p hp ↦ hrt'.2.2.2 p hp, hlive,
    hhole.trans (HoleKept.of_sameOutside hso' fun a h ↦
      hA.kept.getRt (fun ho ↦ (hW hlimq a h).1.2 (.inl ho)) (hW hlimq a h).1.1), hX.1, hX.2,
    fun σs stk objs hs ↦ F.keys.2.2.2.2.1 σs stk objs hs _ fun p hp ↦ hchg p hp⟩
  refine hchg a fun h ↦ ha ?_
  rcases h with h | h | h | h
  · exact .inr (.inr (.inl ⟨(keysRegions_off F h).2.1, h⟩))
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr h))

/-- `KEYS`'s address from RAX's ghost. -/
theorem kSym_eval {k : Nat} {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} (h : g 20 = tb) :
    kSym.eval (c.envAt k g d) = keysCell tb := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  show g 20 + _ = _
  rw [h]
  rfl

/-- **`c1` to `c2`**: `lea KEYS@DTPOFF(%rax), %rbx`; `KEYS` becomes region 1. -/
theorem c1_step {k : Nat} (hp : Placed code k) (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (KOut σ0 S tb m0) NoH c1 (P1 rt σ0 tb m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k m0 16 (KOut σ0 S tb m0) NoH c2 (P2 rt σ0 tb m0) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hmap, hnw, -, hkb⟩ := keys_ok F
  have h17 := base17 hA
  refine At2.walk hp hA (cuts := [5]) (jt := jumpTable code) wC1 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hg : gOf [(21, kSym)] (c1.envAt k g st.data) 21 = keysCell tb := kSym_eval hA.p.2.1
  have hk' : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  refine .done _ ⟨_, At2.next (B := c2) hA hm hpc (σ := [(21, kSym)]) (p := 1) (lim := [])
    (by decide +kernel) ?_ ?_ (fun q hq ↦ by cases hq) ?_ ⟨⟨hm.df.trans hA.p.1.1, ?_⟩, hg, fun a ha ↦ ?_⟩⟩
  · intro r hr b n hb
    have hb' : ([(gOf [(21, kSym)] (c1.envAt k g st.data) 17, 24),
        (gOf [(21, kSym)] (c1.envAt k g st.data) 21, 24)] : List _)[r]? = some (b, n) := hb
    rw [hg] at hb'
    rcases r with _ | _ | r
    · omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      refine ⟨fun i hi ↦ hk'.getRt (hkb i hi).2.2 (hmap i hi), hnw, fun r2 b2 n2 hne hb2 _ ↦ ?_,
        fun h ↦ absurd (List.mem_singleton_self 1) h, fun _ i hi ↦ .inl (.inr ⟨_, List.mem_cons_self,
          (ProverAsm.Runtime.inRange_nat hnw).mpr ⟨by rw [ProverAsm.Runtime.X64.FinishGrow.toNat_off hnw hi]; omega,
            by rw [ProverAsm.Runtime.X64.FinishGrow.toNat_off hnw hi]; omega⟩⟩)⟩
      rcases r2 with _ | _ | r2
      · have hb2' : ([(gOf [(21, kSym)] (c1.envAt k g st.data) 17, 24),
            (keysCell tb, 24)] : List _)[0]? = some (b2, n2) := by rw [← hg]; exact hb2
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨hb2e, rfl⟩ := hb2'
        have e17 : gOf [(21, kSym)] (c1.envAt k g st.data) 17 = g 17 := rfl
        rw [← hb2e, e17, h17]
        exact keys_apart_frame F hS
      · exact absurd rfl hne
      · simp [Cut.regions_get, c2] at hb2
    · simp at hb'
  · -- The aliases: RAX plus `KEYS`'s `@DTPOFF` is region 1's base; plus `16`, its byte `16`.
    have hb1 : (c2.envAt k (gOf [(21, kSym)] (c1.envAt k g st.data)) st'.data).base 1 =
        keysCell tb := by
      rw [Env.base_eq (n := 24) (show (c2.regions (gOf [(21, kSym)] (c1.envAt k g st.data)))[1]? =
        some (gOf [(21, kSym)] (c1.envAt k g st.data) 21, 24) from rfl), hg]
    have h20 : gOf [(21, kSym)] (c1.envAt k g st.data) 20 = tb := hA.p.2.1
    intro q hq
    simp only [c2, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hb1, kSym_eval h20, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [hb1]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      change gOf [(21, kSym)] (c1.envAt k g st.data) 20 + _ = _
      rw [h20, keysCell, BitVec.add_assoc]
      congr 2
  · intro a h
    exact h.elim (fun h ↦ .inl (covered_all (σ := [(21, kSym)]) (B := c2) (ex := []) (fun _ _ ↦ rfl)
      (by decide +kernel) h)) False.elim
  · obtain ⟨-, hhole, σ1, hrt, hlive⟩ := hA.p.1
    have hso := hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)
    have hW : ∀ a, InLim (c1.envAt k g st.data) [] a → False := fun _ ⟨_, hq, _⟩ ↦ by cases hq
    exact ⟨hhole.trans (HoleKept.of_sameOutside hso fun a h ↦ (hW a h).elim), σ1,
      ProverAsm.Runtime.X64.OutFrame.RtAt.frame (S := S) (fsz := 16) hrt hso (hm.kept_ro hA.wf)
        (fun a h ↦ (hW a h).elim) (fun _ _ _ _ h ↦ hW _ h), hlive⟩
  · exact (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel) a fun ⟨_, hq, _⟩ ↦ by cases hq).trans
      (hA.p.2.2 a ha)

/-- **`RtK` across a walk** whose writes lie in the frame's first 16 bytes and `KEYS`. -/
theorem rtk_walk {k : Nat} (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 16 (KOut σ0 S tb m0) NoH c P g st (rtRel σ0.own)) (hP : RtK rt σ0 m0 st.data)
    (he : ∀ r b n, (c.envAt k g st.data).regions[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 16 ∧ n = 24) ∨ (r = 1 ∧ b = keysCell tb ∧ n = 24))
    (hm : Match (c.envAt k g st.data) S' st'.data) (hw : writesWithin S' lim = true)
    (hL : lim.all okk = true) : RtK rt σ0 m0 st'.data := by
  obtain ⟨hdf, hhole, σ1, hrt, hlive⟩ := hP
  have hso := hm.sameOutside_within hA.wf hw
  have hW : ∀ a, InLim (c.envAt k g st.data) lim a → _ := fun a h ↦ wr_ok F hS (inLim_k F hS he hL h)
  exact ⟨hm.df.trans hdf, hhole.trans (HoleKept.of_sameOutside hso fun a h ↦
      hA.kept.getRt (fun ho ↦ (hW a h).1.2 (.inl ho)) (hW a h).1.1),
    σ1, ProverAsm.Runtime.X64.OutFrame.RtAt.frame hrt hso (hm.kept_ro hA.wf)
      (fun a h ↦ (hW a h).1) (fun l hl i hi h ↦ (hW _ h).2.1 l hl i hi rfl), hlive⟩

/-- The regions of a cut with the frame and `KEYS` at ghosts `17` and `21`. -/
theorem he2 {k : Nat} {c : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hrs : c.rs = [(17, 24), (21, 24)]) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 16)
    (h21 : g 21 = keysCell tb) :
    ∀ r b n, (c.envAt k g d).regions[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 16 ∧ n = 24) ∨ (r = 1 ∧ b = keysCell tb ∧ n = 24) := by
  refine regs_he (.inr ?_)
  show c.rs.map (fun p ↦ (g p.1, p.2)) = _
  rw [hrs]
  simp [h17, h21]

/-- The regions of a cut with the frame alone at ghost `17`. -/
theorem he1 {k : Nat} {c : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hrs : c.rs = [(17, 24)]) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 16) :
    ∀ r b n, (c.envAt k g d).regions[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m0 - BitVec.ofNat 64 16 ∧ n = 24) ∨ (r = 1 ∧ b = keysCell tb ∧ n = 24) := by
  refine regs_he (.inl ?_)
  show c.rs.map (fun p ↦ (g p.1, p.2)) = _
  rw [hrs]
  simp [h17]

/-- `OS_FUNCTIONS` is one of `hrkWrites`. -/
theorem os_mem : (addrOf hrkOsFunctions, 8) ∈ hrkWrites := List.mem_append_right _ (List.mem_singleton_self _)

/-- **`c2`**: the keys drawn, they are read, the first counted up, and the function returns; else
on to the call (`cX`). -/
theorem c2_step {k : Nat} (hp : Placed code k) (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (KOut σ0 S tb m0) NoH c2 (P2 rt σ0 tb m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt S SM tb σ0 m0 st' ∨
      ∃ g', At2 k m0 16 (KOut σ0 S tb m0) NoH cX (PX rt σ0 tb m0) g' st' (rtRel σ0.own)) st := by
  have he := he2 (k := k) (d := st.data) (c := c2) rfl (base17 hA) hA.p.2.1
  refine At2.walk hp hA (cuts := [15]) (jt := jumpTable code) wC2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hnd : ¬KeysDrawn tb m0.dmem := fun hd ↦ by
      have hw : wordOf st.data.dmem (keysCell tb + BitVec.ofNat 64 16) 1 = 1 :=
        (wordOf_congr fun i hi ↦ hA.p.2.2 _ (.inl ⟨_, List.mem_cons_self, by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact inRange_lt (by omega)⟩)).trans hd.2
      have hl : (c2.envAt k g st.data).load 1 16 1 = 1#64 := by
        rw [ProverX64V3Clmul.Shim.Drop.loadW,
          Env.base_eq (n := 24) (show (c2.regions g)[1]? = some (g 21, 24) from rfl), hA.p.2.1]
        show BitVec.ofNat 64 (wordOf st.data.dmem _ 1) = _
        rw [hw]
      have hc1 : (!CmpOp.apply .eq .W8 ((c2.envAt k g st.data).load 1 16 1) (BitVec.ofNat 64 1)) = true := hc.1
      rw [hl] at hc1
      exact absurd hc1 (by decide)
    have hg : gOf [(24, .ptr 1 0)] (c2.envAt k g st.data) 24 = keysCell tb := by
      show (c2.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (n := 24) (show (c2.regions g)[1]? = some (g 21, 24) from rfl), hA.p.2.1]
      exact BitVec.add_zero _
    refine .done _ (.inr ⟨_, At2.next (B := cX) hA hm hpc (σ := [(24, .ptr 1 0)]) (p := 1) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq)
      (fun a h ↦ h.elim (fun h ↦ .inl (covered_all (σ := [(24, .ptr 1 0)]) (B := cX) (ex := [])
        (fun _ _ ↦ rfl) (by decide +kernel) h)) False.elim)
      ⟨rtk_walk F hS hA hA.p.1 he hm (lim := []) (by decide +kernel) (by decide), hg, fun a ha ↦
        (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel) a fun ⟨_, hq, _⟩ ↦ by cases hq).trans
          (hA.p.2.2 a ha), hnd⟩⟩)
  · have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 8)]) (by decide +kernel)
    have hW : AgreeOn m0.dmem st'.data.dmem hrkWrites := fun r hr i hi ↦ by
      have ha : InRegions hrkRegions (r.1 + BitVec.ofNat 64 i) :=
        ⟨r, List.mem_append_left _ hr, inRange_lt hi⟩
      exact (hso _ fun h ↦ hrk_off F hS he (by decide) h ha).trans (hA.p.2.2 _ (hrk_reads ha))
    have hd : KeysDrawn tb m0.dmem := by
      have hl : (c2.envAt k g st.data).load 1 16 1 = BitVec.ofNat 64 (wordOf st.data.dmem (keysCell tb + BitVec.ofNat 64 16) 1) := by
        rw [ProverX64V3Clmul.Shim.Drop.loadW,
          Env.base_eq (n := 24) (show (c2.regions g)[1]? = some (g 21, 24) from rfl), hA.p.2.1]
        rfl
      have hc1 : (!CmpOp.apply .eq .W8 ((c2.envAt k g st.data).load 1 16 1) (BitVec.ofNat 64 1)) = false := hc.1
      rw [hl, Bool.not_eq_false'] at hc1
      have hbyte : ∀ n < 256, CmpOp.apply .eq .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = true → n = 1 := by decide +kernel
      refine ⟨fun i hi ↦ ?_, Eq.trans (wordOf_congr fun i hi ↦ ?_) (hbyte _ (wordOf_lt_pow _ _ 1) hc1)⟩ <;>
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      · exact (keys_ok F).1 _ (by omega)
      · exact (hA.p.2.2 _ (.inl ⟨_, List.mem_cons_self, inRange_lt (by omega)⟩)).symm
    have hk : KeysDrawn tb st'.data.dmem := wordAt_same hd fun i hi ↦ by
      have hnw := (keys_ok F).2.1
      unfold NoWrap at hnw
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine (hso _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_).trans
        (hA.p.2.2 _ (.inl ⟨_, List.mem_cons_self, inRange_lt (by omega)⟩))
      rw [List.mem_singleton] at hq
      subst hq
      rcases he _ _ _ hb with ⟨h, -, -⟩ | ⟨-, rfl, rfl⟩
      · exact absurd h (by decide)
      · simp only at h2
        rw [toNat_add_ofNat _ _ (by omega)] at h2
        omega
    exact .done _ (.inl (ret_done F hS hA hA.p.1 he hm hpc (lim := [(1, 0, 8)]) (by decide +kernel)
      (by decide) ⟨randomStatics_congr F.init.1 hW, fun _ ↦ ⟨hk, hW⟩⟩ ⟨hk, .inl (hW _ os_mem)⟩))

/-- **`cX`**: the call of `hashmap_random_keys`, used with what follows its return, from `c3` on. -/
theorem cX_cont {k Sh : Nat} (hp : Placed code k) {Q : MachineState → Prop} {Pm : Prop}
    (hhrk : LeafCont Q Pm rt Sh)
    (hSh : Sh + 16 ≤ S) (F : Pre rt S SM tb σ0 m0)
    (hpm : Pm → ProverAsm.Runtime.Hrk.PathMaskAt m0.dmem) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (KOut σ0 S tb m0) NoH cX (PX rt σ0 tb m0) g st (rtRel σ0.own))
    (kK : ∀ g' st', At2 k m0 16 (KOut σ0 S tb m0) NoH c3 (P3 rt σ0 tb m0) g' st' (rtRel σ0.own) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hS : 16 ≤ S := by omega
  have h17 := base17 hA
  have he := he1 (k := k) (d := st.data) (c := cX) (tb := tb) rfl h17
  obtain ⟨⟨hdf, hhole, σ1, hrt, hlive⟩, h24, hkp, hnd⟩ := hA.p
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wCX ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 16 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (cX.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (n := 24) (show (cX.regions g)[0]? = some (g 17, 24) from rfl), h17]
    exact BitVec.add_zero _
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨hdf1, hhole1, σ1', hrt1, hlive1⟩ :=
    rtk_walk F hS hA ⟨hdf, hhole, σ1, hrt, hlive⟩ he hm (lim := [(0, 0, 16)]) (by decide +kernel)
      (by decide)
  have hrbx : reg st1.data .rbx = keysCell tb := (hm.regs .rbx (.var 24) rfl).trans h24
  -- Its entry state: the statics and what it reads are as at this function's entry.
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 16)]) (by decide +kernel)
  have hkp1 : Kp tb m0 st1.data := fun a ha ↦
    (hso1 a fun h ↦ (reads_ok F ha).2.1 (inLim_fr F hS he h)).trans (hkp a ha)
  have h16 : (rspOf m0).toNat % 16 = 8 := F.init.2.2.2.2.2.2.2.1
  have hinit : RandomInit Sh σ1' st1.data := by
    refine RandomInit.later F.init (randomStatics_congr F.init.1 fun r hr i hi ↦
        hkp1 _ (.inl ⟨r, List.mem_cons_of_mem _ hr, inRange_lt hi⟩))
      (fun r hr i hi ↦ hkp1 _ (.inr ⟨r, hr, inRange_lt hi⟩)) ?_ fun p hp ↦ ?_
    · obtain ⟨hS0, -, -⟩ := F.rt.1
      rw [hrsp, rsp_sub (by omega)]
      omega
    · obtain ⟨hmp, hns, hno⟩ := reads_ok F (hrk_reads hp)
      refine ⟨fun h ↦ hns (scratchRet_callee F.rt hSh hrsp h), fun h ↦ ?_⟩
      rcases hrt1.2.2.2 p h with h | h
      · exact hno h
      · unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at hmp
        cases hmp
  have hs : st1 = ⟨st1.data, Kraken.label! ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.entryLabel⟩ := by
    obtain ⟨_, _⟩ := st1
    exact congrArg _ hpc.1
  rw [hs]
  refine hhrk σ1' st1.data ⟨⟨rtpre_of_rtAt F.rt hSh hrsp hk1 hrt1, by call_rule hdf1, hinit, fun r hr i hi ↦ by
      rw [hkp1 _ (.inl ⟨r, List.mem_cons_of_mem _ hr, inRange_lt hi⟩)]
      exact (F.keys.2.2.2.1 r (List.mem_cons_of_mem _ hr)).1 i hi⟩, fun h i hi ↦
      (hkp1 _ (.inr ⟨((Kraken.label! ".LCPI1124_0").toBitVec, 16), by simp [hrkReads, hrkImageReads],
        inRange_lt hi⟩)).trans (hpm h i hi)⟩ fun st2 hpc2 hsp2 hq ↦ kK _ st2 (At2.call_result
    (Qc := fun m m' ↦ (∃ σ', RtPost rt Sh σ1' σ' (InRegions hrkWrites) m m' ∧ NoGift σ1' σ' m ∧ σ'.live = σ1'.live ∧
      HoleKept m m' ∧ RandomStatics m'.dmem) ∧ m'.df = false ∧ ProverAsm.Runtime.Hrk.OsStep m.dmem m'.dmem) hA hm rfl (B := c3)
    (σ := [(21, .var 24)]) (res := [(.rax, 22), (.rdx, 23)]) (resM := []) (p := 1)
    (lim := [(0, 0, 16)]) (clim := []) (cp := [])
    (Rc := fun a ↦ σ1'.own a ∨ scratch st1.data Sh a ∨
      InRegions hrkWrites a ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) (hpc2.trans hpc.2) hsp2 hq ?_)
  intro st2 ⟨⟨σ', hpost, hng, hlive', hhole', hrs⟩, hdf2, hos⟩
  have hg21 : gC [(21, .var 24)] [(.rax, 22), (.rdx, 23)] [] (cX.envAt k g st.data) st2.data 21 =
      keysCell tb := h24
  obtain ⟨hmap, hnw, -, hb⟩ := keys_ok F
  refine ⟨effK hpost hk1 hrt1.2.2.2
      (fun a h ↦ .inl (scratch_out F.rt hSh hrsp h))
      (fun a ⟨r, hr, h⟩ ↦ .inr ⟨r, List.mem_cons_of_mem _ hr, h⟩)
      (fun r b n hr i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
      (fun r b n hr i hi h ↦ ?_),
    (fun c hc ↦ by cases hc), ?_, (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [(.rax, 22), (.rdx, 23)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) (h.elim id False.elim)), ⟨⟨hdf2, hhole1.trans hhole', σ',
      ⟨hpost.2.1, hpost.2.2.1, hrt1.2.2.1.trans hpost.tail, fun a ha ↦
        (hng a ha).elim (hrt1.2.2.2 a) fun h ↦ hk1.isNoneRt h⟩,
      hlive'.trans hlive1⟩, hg21, hrs, hnd,
      .trans (.inl fun i hi ↦ hkp1 _ (.inl ⟨_, List.mem_cons_of_mem _ os_mem, inRange_lt hi⟩)) hos⟩⟩
  · obtain ⟨r0, rfl, rfl⟩ | ⟨r1, -, -⟩ := he r b n hr
    · obtain ⟨h1, h2, h3, -⟩ := reg_apart F hSh hrsp hrt1.2.2.2 (.inl ⟨rfl, rfl⟩) hi
      rcases h with h | h | h
      · exact h1 h
      · exact h2 h
      · exact h3 rfl h
    · have : (cX.regions g)[r]? = none := by
        rw [Cut.regions_get, show cX.rs = [(17, 24)] from rfl, r1]
        rfl
      rw [show (cX.envAt k g st.data).regions = cX.regions g from rfl, this] at hr
      cases hr
  · -- `KEYS`, the new region 1, born.
    refine fresh2_new (by rfl) (List.mem_singleton_self 1)
      (b := keysCell tb) (n := 24) (by show some (_, _) = _; rw [hg21]) (fun i hi ↦ hpost.keep.getRt
        (reg_apart F hSh hrsp hrt1.2.2.2 (.inr ⟨rfl, rfl⟩) hi).1 (hk1.getRt (hb i hi).2.2 (hmap i hi)))
      hnw (fun r2 b2 n2 hne hb2 _ ↦ ?_) fun i hi ↦ .inl (.inr ⟨_, List.mem_cons_self,
        (ProverAsm.Runtime.inRange_nat hnw).mpr ⟨by rw [ProverAsm.Runtime.X64.FinishGrow.toNat_off hnw hi]; omega,
          by rw [ProverAsm.Runtime.X64.FinishGrow.toNat_off hnw hi]; omega⟩⟩)
    rcases r2 with _ | _ | r2
    · have hb2' : (some (gC [(21, .var 24)] [(.rax, 22), (.rdx, 23)] []
          (cX.envAt k g st.data) st2.data 17, 24) : Option _) = some (b2, n2) := hb2
      simp only [Option.some.injEq, Prod.mk.injEq] at hb2'
      obtain ⟨hb2e, rfl⟩ := hb2'
      rw [← hb2e, show gC [(21, .var 24)] [(.rax, 22), (.rdx, 23)] [] (cX.envAt k g st.data)
        st2.data 17 = g 17 from rfl, h17]
      exact keys_apart_frame F hS
    · exact absurd rfl hne
    · simp [Cut.regions_get, c3] at hb2

/-- **`cX`**: the call of `hashmap_random_keys` (`LeafSpecIn`), then `c3`, or a stop of it. -/
theorem cX_step {k Sh : Nat} (hp : Placed code k) {Stp : MachineState → Prop} {Pm : Prop}
    (hhrk : LeafSpecOr Stp Pm rt Sh)
    (hSh : Sh + 16 ≤ S) (F : Pre rt S SM tb σ0 m0)
    (hpm : Pm → ProverAsm.Runtime.Hrk.PathMaskAt m0.dmem) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (KOut σ0 S tb m0) NoH cX (PX rt σ0 tb m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k m0 16 (KOut σ0 S tb m0) NoH c3 (P3 rt σ0 tb m0) g' st' (rtRel σ0.own)) ∨
        Stp st') st :=
  cX_cont hp (fun σ m h k ↦ (hhrk σ m h).bind fun r h ↦ h.elim (fun h ↦ k r h.1 h.2.1 h.2.2) fun h ↦ .done _ (.inr h)) hSh F hpm hA fun g' _ h ↦ .done _ (.inl ⟨g', h⟩)

/-- **`c3`**: the keys stored, the state byte `1`, the first counted up, and the return. -/
theorem c3_step {k : Nat} (hp : Placed code k) (F : Pre rt S SM tb σ0 m0) (hS : 16 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 16 (KOut σ0 S tb m0) NoH c3 (P3 rt σ0 tb m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S SM tb σ0 m0) st := by
  have he := he2 (k := k) (d := st.data) (c := c3) rfl (base17 hA) hA.p.2.1
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wC3 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 24)]) (by decide +kernel)
  have hoff : AgreeOn st.data.dmem st'.data.dmem hrkWrites := fun r hr i hi ↦ hso _ fun h ↦
    hrk_off F hS he (by decide) h ⟨r, List.mem_append_left _ hr, inRange_lt hi⟩
  have hk : KeysDrawn tb st'.data.dmem := ProverAsm.Runtime.Hrk.word_written hm (r := 1) (o := 16) (n := 1)
    (b := keysCell tb) (sz := 24) (by show some (g 21, 24) = _; rw [hA.p.2.1]) (by decide) (v := .lit 1) (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rfl) (by simp only [Sym.eval]; decide)
  exact .done _ (ret_done F hS hA hA.p.1 he hm hpc (lim := [(1, 0, 24)]) (by decide +kernel)
    (by decide) ⟨randomStatics_congr hA.p.2.2.1 hoff, fun h ↦ absurd h hA.p.2.2.2.1⟩
    ⟨hk, hA.p.2.2.2.2.trans (.inl (hoff _ os_mem))⟩)

end

/-! ## The contract -/

/-- **`RandomStateSpec` with stops in `Stp`**: `RandomState::new` returns as `RandomStateSpec` says and
with the keys drawn (`KeysSet`), or it is at a stop
entry in a state of `Stp`. -/
@[expose] public def RandomStateSpecIn (Stp : MachineState → Prop) (Pm : Prop) (rt : Runtime) (S : Nat)
    (SM : BitVec 64 → Prop) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOrStopIn Stp (Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel)
    (fun m ↦ (CallRule m ∧ RtPre rt S σ m ∧ KeysPre SM tb σ m S) ∧
      (Pm → ProverAsm.Runtime.Hrk.PathMaskAt m.dmem)) (fun m m' ↦ Post rt S SM tb σ m m' ∧ KeysSet tb m.dmem m'.dmem)

/-- **`RandomStateSpec` with stops in `Stp`**: `RandomState::new` returns as `RandomStateSpec` says and
with the keys drawn (`KeysSet`), or it ends
in `Stp`, any set of states. -/
@[expose] public def RandomStateSpecTo (Stp : MachineState → Prop) (Pm : Prop) (rt : Runtime) (S : Nat)
    (SM : BitVec 64 → Prop) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOr Stp (Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel)
    (fun m ↦ (CallRule m ∧ RtPre rt S σ m ∧ KeysPre SM tb σ m S) ∧
      (Pm → ProverAsm.Runtime.Hrk.PathMaskAt m.dmem)) (fun m m' ↦ Post rt S SM tb σ m m' ∧ KeysSet tb m.dmem m'.dmem)

/-- **`RandomState::new`'s keys, where `hashmap_random_keys` is used with what follows its return**, for the ends `Q`: if the run comes to `Q` from each return with `RandomStateSpec`'s postcondition, it comes to `Q` from the call. -/
public theorem randomState_cont {k : Nat} {rt : Runtime} {S St Sh : Nat} {SM : BitVec 64 → Prop}
    {tb : BitVec 64} {Q : MachineState → Prop} {Pm : Prop} (hp : Placed code k) (htls : TlsGetAddrSpec rt St tb)
    (hplt : PltJmp "__tls_get_addr") (hhrk : LeafCont Q Pm rt Sh) (hSt : St + 16 ≤ S)
    (hSh : Sh + 16 ≤ S) {σ0 : RtState} {m0 : MachineData} (hpre : CallRule m0 ∧ RtPre rt S σ0 m0 ∧ KeysPre SM tb σ0 m0 S) (hpm : Pm → ProverAsm.Runtime.Hrk.PathMaskAt m0.dmem)
    (kR : ∀ r : MachineState, r.pc = retOf m0 → rspOf r.data = rspOf m0 + 8#64 → Post rt S SM tb σ0 m0 r.data ∧ KeysSet tb m0.dmem r.data.dmem → Eventually (step1 Host.exe) Q r) :
    Eventually (step1 Host.exe) Q ⟨m0, Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel⟩ := by
  have F : Pre rt S SM tb σ0 m0 := ⟨hpre.1, hpre.2.1, hpre.2.2⟩
  have hS : 16 ≤ S := by omega
  rw [show Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel = Host.addrOf k
    from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step hp htls hplt hSt F) fun st ⟨_, h⟩ ↦ ?_
  refine Eventually.bind (c1_step hp F hS h) fun st ⟨_, h⟩ ↦ ?_
  refine Eventually.bind (c2_step hp F hS h) fun st h ↦ ?_
  rcases h with h | ⟨_, h⟩
  · exact kR st h.1 h.2.1 h.2.2
  · exact cX_cont hp hhrk hSh F hpm h fun _ _ h ↦ (c3_step hp F hS h).bind fun r h ↦ kR r h.1 h.2.1 h.2.2

/-- **`RandomState::new`'s keys**, placed at `k`, given `__tls_get_addr`'s contract (and its procedure linkage table
entry) and `hashmap_random_keys`'s with ends in `Stp`, each with 16 bytes less of stack: it returns as
`RandomStateSpec` says, or the leaf ends in `Stp`. The leaf's entry state is proved here, at its call. -/
public theorem randomState_specTo {k : Nat} {rt : Runtime} {S St Sh : Nat} {SM : BitVec 64 → Prop}
    {tb : BitVec 64} {Stp : MachineState → Prop} {Pm : Prop} (hp : Placed code k) (htls : TlsGetAddrSpec rt St tb)
    (hplt : PltJmp "__tls_get_addr") (hhrk : LeafSpecOr Stp Pm rt Sh) (hSt : St + 16 ≤ S)
    (hSh : Sh + 16 ≤ S) : RandomStateSpecTo Stp Pm rt S SM tb := fun _ _ hm ↦
  randomState_cont hp htls hplt (fun σ m h k ↦ (hhrk σ m h).bind fun r h ↦ h.elim (fun h ↦ k r h.1 h.2.1 h.2.2) fun h ↦ .done _ (.inr h)) hSt hSh hm.1 hm.2 fun _ h1 h2 h3 ↦ .done _ (.inl ⟨h1, h2, h3⟩)

/-- **The same with stops**: a state of `Stp` that is at a stop entry. -/
public theorem randomState_specIn {k : Nat} {rt : Runtime} {S St Sh : Nat} {SM : BitVec 64 → Prop}
    {tb : BitVec 64} {Stp : MachineState → Prop} {Pm : Prop} (hp : Placed code k) (htls : TlsGetAddrSpec rt St tb)
    (hplt : PltJmp "__tls_get_addr") (hhrk : LeafSpecIn Stp Pm rt Sh) (hSt : St + 16 ≤ S)
    (hSh : Sh + 16 ≤ S) : RandomStateSpecIn Stp Pm rt S SM tb :=
  randomState_specTo (Stp := fun st ↦ AtStop st ∧ Stp st) hp htls hplt hhrk hSt hSh

end

#guard_axioms randomState_cont
#guard_axioms randomState_specTo
#guard_axioms randomState_specIn

end ProverX64V3Clmul.Shim.StartK.RandomNew
