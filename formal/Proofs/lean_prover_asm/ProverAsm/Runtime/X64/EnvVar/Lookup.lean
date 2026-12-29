module

public meta import ProverAsm.Runtime.X64.Spawn.Contract
public import Bridge.ProverAsm.Statement.Runtime.Env
public import Bridge.ProverX64V3Clmul.Code.Runtime.EnvVarInner
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.EnvVarInner
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Spawn.Getenv
public import ProverAsm.Runtime.X64.Topology.Inner.Call
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# The lookup of `DBG_PROF`: `std::env::var::inner` with the variable unset

The pinned `std::env::var::inner(res, key, len)` on the key `DBG_PROF`. It copies the key and a zero byte to its frame
(`memcpy`), looks for a zero byte among the 9 bytes (found at `8`, the key's length, as `CStr` asks), calls the closure
of `std::sys::env::unix::getenv`, which holds `ENV_LOCK` for reading around the C library's `getenv`, and stores
`Err(VarError::NotPresent)`: `2 ^ 64 - 1` at `8` of the result, then `1` at `0`. It allocates nothing.

- `stores`: from the closure's return with the tag "no value" to the function's return.
- `from_null`: from the return of the C library's `getenv` with `0`, in the closure, to the function's return.
- `lookup`: the whole call. `envVar_of_pin`: the same, in the form of `EnvVarDbgProfSpec`.

What the call takes: `GetenvUnsetSpec` (a premise about the process's environment), `memcpy`'s contract, and the GOT
slots of `getenv` and `strlen` (`SlotOk`), which `EnvVarPre` does not have.

## The walks

Regions: `0` the frame, 464 bytes below the entry's RSP and the return address; `1` the result's first 16 bytes; `2`
`ENV_LOCK`; read only, `3` to `5` the GOT slots of `memcpy`, `getenv` and `strlen`. The key's copy is at `16` of the
frame, the closure's result at `400`. The cuts are the calls' returns, `12` and `29`.
-/

namespace ProverAsm.Runtime.EnvVar

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverAsm.Runtime.Spawn
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped
  not_isNone_of_isSome)
open ProverX64V3Clmul.Runtime.EnvVarInner (code jumpTargets)

@[expose] public section

/-- The regions' sizes. -/
def sizes : List Nat := [472, 16, 12, 8, 8, 8]

/-- A state with the registers `regs` and the bytes `known`. -/
def cut (known : List Write) (regs : List (Reg64 × Sym)) : SState :=
  { init sizes regs [(gotLabel "memcpy", 3)] with known := known, roRegions := [3, 4, 5] }

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 456), (.rbx, .ptr 1 0)]

/-- The key's copy, byte by byte. -/
def keyW : List Write :=
  [⟨0, 16, 1, .lit 68⟩, ⟨0, 17, 1, .lit 66⟩, ⟨0, 18, 1, .lit 71⟩, ⟨0, 19, 1, .lit 95⟩, ⟨0, 20, 1, .lit 80⟩,
    ⟨0, 21, 1, .lit 82⟩, ⟨0, 22, 1, .lit 79⟩, ⟨0, 23, 1, .lit 70⟩]

/-- The closure's result: no value. -/
def noneW : List Write := [⟨0, 400, 8, .lit 18446744073709551615⟩]

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [] 0 (cut [⟨3, 0, 8, .label "memcpy"⟩] [(.rsp, .ptr 0 464), (.rdi, .ptr 1 0)])
sym_walk w12 := run code jumpTargets [] 12 (cut keyW ((.r14, .lit 8) :: body))
sym_walk w29 := run code jumpTargets [] 29 (cut noneW body)

@[expose] public section

/-- What the function writes of its caller's: the result's first 16 bytes, `ENV_LOCK`. -/
abbrev wsL [Kraken.Labels] (m0 : MachineData) : List Blk := [(reg m0 .rdi, 16), (envLock, 12)]

/-- What it only reads: the GOT slots. -/
abbrev rsL [Kraken.Labels] : List Blk := [(gotAddr "memcpy", 8), (gotAddr "getenv", 8), (gotAddr "strlen", 8)]

/-- The caller's registers and the return address, by their place in the frame. -/
def saves (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(424, reg m0 .rbx), (432, reg m0 .r12), (440, reg m0 .r14), (448, reg m0 .r15), (456, reg m0 .rbp),
    (464, (retOf m0).toBitVec)]

/-- **The call's entry**: the runtime, 16 bytes to write at RDI, `ENV_LOCK` free, the key `DBG_PROF` off the stack, and
the GOT slots of `getenv` and `strlen`. -/
structure Entry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  ok : CallOk rt S σ0 [] m0
  out : OutOk σ0 S m0 (reg m0 .rdi) 16
  lock : OutOk σ0 S m0 envLock 12
  apart : Apart (reg m0 .rdi) 16 envLock 12
  free : WordAt m0.dmem envLock 4 0
  len : (reg m0 .rdx).toNat = 8
  key : BytesAt m0.dmem (reg m0 .rsi) dbgProfKey
  keyNw : NoWrap (reg m0 .rsi) 8
  keyOff : ∀ i < 8, ¬ scratchRet m0 S (reg m0 .rsi + BitVec.ofNat 64 i)
  slots : ∀ l ∈ ["getenv", "strlen"], SlotOk σ0 S m0 l (wsL m0)

/-- `ENV_LOCK`'s 12 bytes are as at the entry. -/
def LockSame [Kraken.Labels] (m0 m : MachineData) : Prop :=
  ∀ i < 12, m.dmem.get? (envLock + BitVec.ofNat 64 i) = m0.dmem.get? (envLock + BitVec.ofNat 64 i)

/-- **A state of the body.** -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (m : MachineData) : Prop where
  body : Body rt σ0 [] (Wr S (wsL m0) m0) σ0.live m0 σ [] m
  live : σ.live = σ0.live
  rbp : reg m .rbp = frm 464 m0 + BitVec.ofNat 64 456
  rbx : reg m .rbx = reg m0 .rdi
  r13 : reg m .r13 = reg m0 .r13
  df : m.df = false
  saved : ∀ q ∈ saves m0, WordAt m.dmem (frm 464 m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat
  lock : LockSame m0 m

/-- **The call's return**: `Err(VarError::NotPresent)`, the word `1` and the word `2 ^ 64 - 1`. Of the caller's memory
only these 16 bytes changed: neither the result's last 16 bytes nor `ENV_LOCK`. The live blocks are the same, and `Eff`
has the callee-saved registers and the direction flag. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ',
    Eff rt S σ0 σ' (InRange (reg m0 .rdi) 16) [] [] m0 st.data ∧ σ'.live = σ0.live ∧ LockSame m0 st.data ∧
      WordAt st.data.dmem (reg m0 .rdi) 8 1 ∧ WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 (2 ^ 64 - 1)

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S1 : Nat} {σ0 σ σ' : RtState} {m0 m m1 : MachineData} {ret : BitVec 64}

theorem Entry.fn (he : Entry rt S σ0 m0) (hS : 464 ≤ S) : Fn rt S 464 σ0 [] (wsL m0) rsL m0 where
  ok := he.ok
  hF := hS
  ws := fun w hw ↦ by
    simp only [wsL, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨he.out, Nat.zero_lt_succ _, offBlks_nil⟩
    · exact ⟨he.lock, Nat.zero_lt_succ _, offBlks_nil⟩
  wsA := List.pairwise_pair.mpr he.apart
  rs := fun r hr ↦ by
    simp only [rsL, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨(got_slot he.ok (l := "memcpy") (by simp [runtimeSyms])).2.1, Nat.zero_lt_succ _, offBlks_nil⟩
    · exact ⟨(he.slots "getenv" (by simp)).2.1, Nat.zero_lt_succ _, offBlks_nil⟩
    · exact ⟨(he.slots "strlen" (by simp)).2.1, Nat.zero_lt_succ _, offBlks_nil⟩
  wr := fun w hw r hr ↦ by
    simp only [rsL, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have hl : ("memcpy" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
      have hc := (got_slot he.ok hl).2.1
      simp only [wsL, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact apart_got he.out (Nat.zero_lt_succ _) hc hl
      · exact apart_got he.lock (Nat.zero_lt_succ _) hc hl
    · exact (he.slots "getenv" (by simp)).2.2 w hw
    · exact (he.slots "strlen" (by simp)).2.2 w hw

/-- A byte of `ENV_LOCK`. -/
theorem lock_in (he : Entry rt S σ0 m0) {i : Nat} (hi : i < 12) : InBlks (wsL m0) (envLock + BitVec.ofNat 64 i) :=
  ⟨(envLock, 12), by simp, inRange_at he.lock.1.2.1 hi⟩

omit [Kraken.Labels] in
/-- The places of the saved registers. -/
theorem saves_off {q : Nat × BitVec 64} (hq : q ∈ saves m0) : 424 ≤ q.1 ∧ q.1 + 8 ≤ 472 := by
  simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **A walk that writes the frame only keeps the lock.** -/
theorem lock_walk (he : Entry rt S σ0 m0) (hS : 464 ≤ S) (h : LockSame m0 m) {lim : List (Nat × Nat × Nat)}
    (hl : (lim.all fun q ↦ q.1 == 0 && Nat.ble q.2.2 464) = true)
    (hs : SameOutside m.dmem m1.dmem (InLim (env 464 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m) lim)) :
    LockSame m0 m1 := fun i hi' ↦ by
  refine (hs _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_).trans (h i hi')
  have hc := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hc
  obtain ⟨r, lo, hi⟩ := q
  obtain ⟨rfl, hc⟩ := hc
  cases hb
  simp only at h1 h2 hc
  refine ((he.fn hS).ws_byte (lock_in he hi')).2.2 ?_
  have hf := (he.fn hS).frm_toNat
  have h3 := he.ok.1.1.1.1
  rw [scratchRet_iff h3 he.ok.1.1.1.2.1]
  omega

/-- **The body after a call** that writes `G`: the frame below the saved registers, or the lock with the bytes it had. -/
theorem mid_call (he : Entry rt S σ0 m0) (hS : 464 + S1 ≤ S) {G : BitVec 64 → Prop} (hM : Mid rt S σ0 m0 σ m)
    (e : Eff rt S1 σ σ' G [] [] m m1) (hl : σ'.live = σ.live) (hr : rspOf m = frm 464 m0)
    (hG : ∀ p, G p → Wr S (wsL m0) m0 p) (hGs : ∀ o, 424 ≤ o → o < 472 → ¬ G (frm 464 m0 + BitVec.ofNat 64 o))
    (hk : ∀ i < 12, m1.dmem.get? (envLock + BitVec.ofNat 64 i) = m.dmem.get? (envLock + BitVec.ofNat 64 i)) :
    Mid rt S σ0 m0 σ' m1 where
  body := (he.fn (by omega)).back hM.body e hr hS (L' := []) (List.Perm.refl _) fun p hp ↦ .inl (hG p hp)
  live := hl.trans hM.live
  rbp := (e.post.1.1 .rbp rfl).trans hM.rbp
  rbx := (e.post.1.1 .rbx rfl).trans hM.rbx
  r13 := (e.post.1.1 .r13 rfl).trans hM.r13
  df := e.df
  saved := fun q hq ↦ by
    have := saves_off hq
    exact (he.fn (by omega)).call_frm hM.body e hr hS (L' := []) (List.Perm.refl _) (by omega)
      (fun i hi ↦ hGs _ (by omega) (by omega)) (hM.saved q hq)
  lock := fun i hi ↦ (hk i hi).trans (hM.lock i hi)

/-- The body's registers. -/
theorem mid_regs (hM : Mid rt S σ0 m0 σ m) (hr : rspOf m = frm 464 m0 + BitVec.ofNat 64 8) :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (env 464 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m)) body :=
  ⟨hr.trans (ptr_frm 8).symm, hM.rbp.trans (ptr_frm 456).symm, hM.rbx.trans (BitVec.add_zero _).symm, trivial⟩

/-- **A walk's state**, with the known bytes `known`. -/
theorem cutM {known : List Write} {regs : List (Reg64 × Sym)}
    (hr : AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (env 464 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m)) regs)
    (hk : AllOf (fun w ↦ ∃ (b : BitVec 64) (x : BitVec 64),
      (env 464 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m).base w.r = b ∧
      w.v.eval (env 464 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m) = x ∧
      WordAt m.dmem (b + BitVec.ofNat 64 w.off) w.n x.toNat) known) :
    Match (env 464 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m) (cut known regs) m :=
  cut_match (sizes := sizes) (labs := [(gotLabel "memcpy", 3)]) (bounds := []) (aliases := []) (known := known)
    (ro := [3, 4, 5]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ hr ⟨rfl, trivial⟩ trivial trivial hk

/-- **The entry of `getenv`'s closure**, its result at `400` of the frame, the key's copy at `16`. -/
theorem closure_entry (he : Entry rt S σ0 m0) (hS : 464 + S1 ≤ S) (hM : Mid rt S σ0 m0 σ m)
    (hr : rspOf m = frm 464 m0) (hdi : reg m .rdi = frm 464 m0 + BitVec.ofNat 64 400)
    (hsi : reg m .rsi = frm 464 m0 + BitVec.ofNat 64 16)
    (hz : m.dmem.get? (frm 464 m0 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8) = some 0) :
    Getenv.Entry rt S1 σ m := by
  have hf := he.fn (by omega : 464 ≤ S)
  have hB := hM.body
  have ho := (hf.frm_out hB hr hS (o := 400) (n := 24) (by decide) (by decide)).1
  have hk := (hf.frm_out hB hr hS (o := 16) (n := 9) (by decide) (by decide)).1
  have hlk : OutOk σ S1 m envLock 12 :=
    ⟨hB.callerBytes hf.pre hr hS he.lock.1 fun _ _ ↦ not_inBlks_nil, he.lock.2⟩
  have hoff : ∀ {o n : Nat}, o + n ≤ 472 → ∀ i < n, ¬ InRange envLock 12 (frm 464 m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h i hi hp ↦ (hf.ws_byte ⟨(envLock, 12), by simp, hp⟩).2.2 (by rw [addr_add]; exact hf.frm_scr (by omega))
  exact {
    ok := hf.callOk hB hr hS (by decide) hM.df (tk := []) (L' := []) (List.Perm.refl _)
    out := by rw [hdi]; exact ho
    lock := hlk
    apart := by
      rw [hdi]
      exact apart_of_off (by decide) (by decide) ho.1.2.1 hlk.1.2.1 (hoff (by decide))
    free := he.free.of_agree fun i hi ↦ hM.lock i (by omega)
    key := by
      rw [hsi]
      exact ⟨8, hk.1, hz, hoff (by decide)⟩
    slots := fun l hl ↦ by
      obtain ⟨h1, h2, h3⟩ := he.slots l hl
      have hm : (gotAddr l, 8) ∈ rsL := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp
      refine ⟨?_, hB.callerBytes hf.pre hr hS h2 fun _ _ ↦ not_inBlks_nil, fun w hw ↦ ?_⟩
      · have := hf.rs_word hB hm (o := 0) (by simp) (at0 h1)
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
      · simp only [Getenv.wsL, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · simp only [hdi]
          refine apart_of_off (by decide) (by decide) ho.1.2.1 h2.2.1 fun i hi hp ↦ ?_
          obtain ⟨j, hj, hq⟩ := inRange_off hp
          refine (h2.2.2 j hj).2 (hq ▸ ?_)
          rw [addr_add]
          exact hf.frm_scr (by omega)
        · exact h3 _ (by simp) }

/-- **What the closure leaves of `ENV_LOCK`**: its 12 bytes. -/
theorem closure_lock (he : Entry rt S σ0 m0) (hl : LockSame m0 m) (h0 : WordAt m1.dmem envLock 4 0)
    (hr : Getenv.Rest m m1) :
    ∀ i < 12, m1.dmem.get? (envLock + BitVec.ofNat 64 i) = m.dmem.get? (envLock + BitVec.ofNat 64 i) := fun i hi ↦ by
  by_cases h : i < 4
  · have h1 : WordAt m.dmem envLock 4 0 := he.free.of_agree fun i hi ↦ hl i (by omega)
    rw [h0.byte h, h1.byte h]
  · have h1 : WordAt m.dmem (envLock + BitVec.ofNat 64 4) 8 (wordOf m.dmem (envLock + BitVec.ofNat 64 4) 8) :=
      wordAt_self fun j hj ↦ by
        rw [addr_add, hl _ (by omega)]
        exact he.lock.1.1 _ (by omega)
    have h2 := (hr.byte (i := i - 4) (by omega)).trans (h1.byte (i := i - 4) (by omega)).symm
    rwa [addr_add, show 4 + (i - 4) = i by omega] at h2

end

section
variable [Host] {rt : Runtime} {S S0 S1 k kg : Nat} {σ0 σ σ2 : RtState} {m0 m : MachineData}

/-- **The stores**: from the return of `getenv`'s closure with the tag "no value" at `400` of the frame, the function
stores `2 ^ 64 - 1` at `8` of the result and `1` at `0`, and returns. -/
theorem stores (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 m0) (hS : 464 ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 29)) (hr : rspOf st.data = frm 464 m0 + BitVec.ofNat 64 8)
    (hM : Mid rt S σ0 m0 σ st.data)
    (ht : WordAt st.data.dmem (frm 464 m0 + BitVec.ofNat 64 400) 8 (2 ^ 64 - 1)) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hf := he.fn hS
  refine hf.step (vars := fun _ ↦ 0) (ret := 0) hp hM.body wins_nil w29 ⟨trivial, trivial⟩ hpc
    (cutM (mid_regs hM hr) ⟨⟨_, _, rfl, rfl, ht⟩, trivial⟩) [(1, 0, 16)] ⟨⟨_, rfl, rfl⟩, trivial⟩
    (by decide +kernel) ⟨fun st' hh hB hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have ld : ∀ q ∈ saves m0, (Sym.load 0 q.1 8).eval (env 464 (wsL m0) [] rsL m0 (fun _ ↦ 0) 0 st.data) = q.2 :=
    fun q hq ↦ load_frm rfl (hM.saved q hq)
  have w0 := word_written hm (r := 1) (o := 0) (n := 8) (b := reg m0 .rdi) (sz := 16) rfl (by decide) (v := .lit 1)
    (by decide +kernel) (by show (BitVec.ofNat 64 1).toNat < 256 ^ 8; decide)
  have w8 := word_written hm (r := 1) (o := 8) (n := 8) (b := reg m0 .rdi) (sz := 16) rfl (by decide)
    (v := .lit 18446744073709551615)
    (by decide +kernel) (by show (BitVec.ofNat 64 18446744073709551615).toNat < 256 ^ 8; decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  -- The lock, off the result.
  have hlk : LockSame m0 st'.data := fun i hi ↦ (hs _ fun hp ↦ by
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
    rw [List.mem_singleton] at hq
    subst hq
    cases hb
    simp only at h1 h2
    have h3 := he.apart
    have h4 := he.lock.1.2.1
    unfold Apart at h3
    unfold NoWrap at h4
    rw [toNat_add_of_lt (by omega)] at h1 h2
    omega).trans (hM.lock i hi)
  have e : Eff rt S σ0 σ (InBlks (wsL m0)) [] [] m0 st'.data := by
    refine hf.eff hB (List.Perm.refl _) (List.Perm.refl _) (fun _ h ↦ h) (fun r hr ↦ ?_) (hm.df.trans hM.df)
    cases r <;> first
      | (cases hr; done)
      | exact (hm.regs .rbx (.load 0 424 8) rfl).trans (ld (424, reg m0 .rbx) (by simp [saves]))
      | exact (hm.regs .r12 (.load 0 432 8) rfl).trans (ld (432, reg m0 .r12) (by simp [saves]))
      | exact (hm.regs .r14 (.load 0 440 8) rfl).trans (ld (440, reg m0 .r14) (by simp [saves]))
      | exact (hm.regs .r15 (.load 0 448 8) rfl).trans (ld (448, reg m0 .r15) (by simp [saves]))
      | exact (hm.regs .rbp (.load 0 456 8) rfl).trans (ld (456, reg m0 .rbp) (by simp [saves]))
      | exact (hm.regs .r13 (.reg .r13) rfl).trans hM.r13
  refine .done _ ⟨ret_pc rfl (hM.saved (464, (retOf m0).toBitVec) (by simp [saves])) hpc',
    ((hm.regs .rsp (.ptr 0 472) rfl).trans (ptr_frm 472)).trans (frm_ret 464 m0), σ, ?_, hM.live, hlk, w0, w8⟩
  -- The lock's bytes are as they were, so they are not among the call's writes.
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := e.post
  refine { e with post := ⟨h1, h2, h3, fun p hp ↦ ?_, fun p hp ↦ ?_, h6, h7⟩ }
  · by_cases hl : InRange envLock 12 p
    · obtain ⟨i, hi, rfl⟩ := inRange_off hl
      exact hlk i hi
    · refine h4 p fun h ↦ hp (h.imp id fun h ↦ h.imp id fun h ↦ h.imp (fun h ↦ h.imp (fun ⟨b, hb, h⟩ ↦ ?_) id) id)
      simp only [wsL, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact h
      · exact absurd h hl
  · exact (e.noGift p hp).imp id .inl

/-- **From the closure's return**, entered at `m`. -/
theorem from_closure (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 m0) (hS : 464 + S1 ≤ S)
    (hM : Mid rt S σ0 m0 σ m) (hr : rspOf m = frm 464 m0) (hret : retOf m = Host.addrOf (k + 29))
    (hdi : reg m .rdi = frm 464 m0 + BitVec.ofNat 64 400) {st : MachineState}
    (h : Getenv.RetV (fun σ' d blk ↦ σ'.live = σ.live ∧ blk = [] ∧ WordAt d (reg m .rdi) 8 (2 ^ 64 - 1)) rt S1 σ m st) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  obtain ⟨h1, h2, σ', blk, e, h0, hrest, hl, rfl, ht⟩ := h
  have hf := he.fn (by omega : 464 ≤ S)
  rw [hdi] at e ht
  have hk := closure_lock he hM.lock h0 hrest
  refine stores hp he (by omega) (h1.trans hret) (by rw [h2, hr]) (mid_call he hS hM e hl hr (fun p hp ↦ ?_)
    (fun o h1 h2 hp ↦ ?_) hk) ht
  · rcases hp with hp | hp
    · exact hf.frm_wr (by decide) hp
    · exact .inr ⟨(envLock, 12), by simp, hp⟩
  · rcases hp with hp | hp
    · exact hf.frm_off (o := 400) (n := 24) (by decide) h2 (.inr h1) hp
    · exact (hf.ws_byte ⟨(envLock, 12), by simp, hp⟩).2.2 (hf.frm_scr h2)

/-- **From the return of the C library's `getenv` with `0`**, in the closure entered at `m`: the closure stores its tag and
gives the lock back, and the function stores `Err(VarError::NotPresent)` and returns. -/
theorem from_null (hp : NativeRustcX64.Placed code k)
    (hpg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code kg) (he : Entry rt S σ0 m0)
    (hS : 464 + S1 ≤ S) (hS1 : 48 ≤ S1) (hM : Mid rt S σ0 m0 σ m) (hr : rspOf m = frm 464 m0)
    (hret : retOf m = Host.addrOf (k + 29)) (hdi : reg m .rdi = frm 464 m0 + BitVec.ofNat 64 400)
    (hg : Getenv.Entry rt S1 σ m) {st : MachineState} (hpc : st.pc = Host.addrOf (kg + 19)) (hl : σ2.live = σ.live)
    (h : Getenv.Mid rt S1 σ m σ2 [] st.data) (hax : reg st.data .rax = 0) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st :=
  Eventually.bind (Getenv.back19_none hpg hg hS1 hpc h hax)
    fun _ ⟨h1, h2, σ', blk, h3, h4, h5, h6, h7⟩ ↦
      from_closure hp he hS hM hr hret hdi ⟨h1, h2, σ', blk, h3, h4, h5, h6 ▸ hl, h7⟩

/-- **The lookup of `DBG_PROF`**, the variable unset, with 512 bytes of stack besides `S0` for the C library. -/
theorem lookup (hp : NativeRustcX64.Placed code k)
    (hpg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code kg) (hcpy : MemcpySpec S0)
    (hge : Getenv.GetenvUnsetSpec rt S0 (dbgProfKey ++ [0])) (hS : 512 + S0 ≤ S) (he : Entry rt S σ0 m0) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) ⟨m0, Kraken.label! envVarLabel⟩ := by
  rw [show Kraken.label! envVarLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have hS' : 464 ≤ S := by omega
  have hf := he.fn hS'
  have hB0 : Body rt σ0 [] (Wr S (wsL m0) m0) σ0.live m0 σ0 [] m0 := Body.start hf.pre (List.Perm.refl _)
  have hlim : LimIn ((frm 464 m0, 464) :: (wsL m0 ++ [])) [(0, 0, 464)] := ⟨⟨_, rfl, rfl⟩, trivial⟩
  have hslot : WordAt m0.dmem (gotAddr "memcpy" + BitVec.ofNat 64 0) 8 (Kraken.label! "memcpy").toBitVec.toNat :=
    at0 (got_slot he.ok (l := "memcpy") (by simp [runtimeSyms])).1
  refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 12)).toBitVec) hp hB0 wins_nil wEntry ⟨rfl, trivial⟩ rfl
    (cutM (m := m0) (known := [⟨3, 0, 8, .label "memcpy"⟩])
      (regs := [(.rsp, .ptr 0 464), (.rdi, .ptr 1 0)])
      ⟨((ptr_frm 464).trans (frm_top 464 m0)).symm, (BitVec.add_zero _).symm, trivial⟩
      ⟨⟨_, _, rfl, rfl, hslot⟩, trivial⟩)
    [(0, 0, 464)] hlim (by decide +kernel) ⟨fun st1 hh hB hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc1⟩ := hh
  dsimp only at hm hpc1
  have hrsp : rspOf st1.data = frm 464 m0 :=
    (hm.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hrdi : reg st1.data .rdi = frm 464 m0 + BitVec.ofNat 64 16 := (hm.regs .rdi (.ptr 0 16) rfl).trans (ptr_frm 16)
  have hrsi : reg st1.data .rsi = reg m0 .rsi := hm.regs .rsi (.reg .rsi) rfl
  have hrdx : reg st1.data .rdx = reg m0 .rdx := hm.regs .rdx (.reg .rdx) rfl
  have pushed : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 472 → (∀ i < 8, findWrite 0 (o + i) wEntry.S0.mem = some (.reg r, i)) →
      WordAt st1.data.dmem (frm 464 m0 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat := fun o r ho hw ↦
    word_written hm (r := 0) (b := frm 464 m0) (sz := 472) rfl ho (v := .reg r) hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have hM1 : Mid rt S σ0 m0 σ0 st1.data :=
    { body := hB
      live := rfl
      rbp := (hm.regs .rbp (.ptr 0 456) rfl).trans (ptr_frm 456)
      rbx := (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _)
      r13 := hm.regs .r13 (.reg .r13) rfl
      df := hm.df.trans he.ok.1.2.1
      saved := fun q hq ↦ by
        simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact pushed 424 .rbx (by decide) (by decide +kernel)
        · exact pushed 432 .r12 (by decide) (by decide +kernel)
        · exact pushed 440 .r14 (by decide) (by decide +kernel)
        · exact pushed 448 .r15 (by decide) (by decide +kernel)
        · exact pushed 456 .rbp (by decide) (by decide +kernel)
        · exact hf.keep hB0 wins_nil hlim hs rfl (Nat.le_refl _) hf.ret_word
      lock := lock_walk he hS' (fun _ _ ↦ rfl) (by decide) hs }
  -- `memcpy`.
  have hSc : 464 + S0 ≤ S := by omega
  have hok := hf.callOk hB hrsp hSc (by decide) hM1.df (tk := []) (L' := []) (List.Perm.refl _)
  have hst := hok.1.1.1
  have hbuf := (hf.frm_out hB hrsp hSc (o := 16) (n := 8) (by decide) (by decide)).1
  have hkey : BytesAt st1.data.dmem (reg m0 .rsi) dbgProfKey := fun i hi ↦
    (hs _ fun hp ↦ he.keyOff i hi (hf.lim_frm (Nat.le_refl _) hp).2.2).trans (he.key i hi)
  refine Eventually.bind (Spec.apply hcpy hpc1.1 (by
    refine ⟨?_, hst, hM1.df⟩
    unfold MemcpyPre
    simp only [hrdi, hrsi, hrdx, he.len]
    refine ⟨ProverX64V3Clmul.Runtime.StackOk.mono hst (Nat.zero_le _), hbuf.1.1, fun i hi ↦ ?_, hbuf.1.2.1, he.keyNw, ?_, ?_⟩
    · rw [hkey i hi]
      rfl
    · refine Or.symm (apart_of_off (by decide) (by decide) he.keyNw hbuf.1.2.1 fun i hi hin ↦ ?_)
      obtain ⟨j, hj, he'⟩ := inRange_off hin
      refine he.keyOff i hi (he' ▸ ?_)
      rw [addr_add]
      exact hf.frm_scr (by omega)
    · refine Or.symm (apart_of_off (by decide) (by decide) hst.2.1 hbuf.1.2.1 fun i hi hin ↦ ?_)
      obtain ⟨j, hj, he'⟩ := inRange_off hin
      refine (hbuf.1.2.2 j hj).2 (he' ▸ ?_)
      rw [scratchRet_iff hst.1 hst.2.1, toNat_add_of_lt (by have := hst.2.1; omega)]
      omega)) fun st2 ⟨h1, h2, h3, h4⟩ ↦ ?_
  have e := Eff.of_memcpy hok.1.1 h3 h4 (by rw [hrdi, hrdx, he.len]; exact hbuf.1) (by rw [hrdi, hrdx, he.len]; exact hbuf.2)
  have hcp := Topo.Inner.cpy_bytes h3 (by
      rw [hrdi, hrdx, he.len]
      intro p hp hsc
      obtain ⟨j, hj, rfl⟩ := inRange_off hp
      exact (hbuf.1.2.2 j hj).2 (scratch_ret hst hsc)) (by rw [hrdi, hrdx, he.len]; exact hbuf.1.2.1)
  rw [hrdi, hrdx, he.len] at e
  rw [hrdi, hrdx, he.len, hrsi] at hcp
  have hcopy : ∀ i (hi : i < 8), st2.data.dmem.get? (frm 464 m0 + BitVec.ofNat 64 16 + BitVec.ofNat 64 i) =
      some (dbgProfKey[i]'hi) := fun i hi ↦ by
    have h5 := hcp i (by simpa only [NativeRustcX64.bytesOf, List.length_map, List.length_range] using hi)
    rw [h5]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [hkey i hi]
    rfl
  have hM2 : Mid rt S σ0 m0 σ0 st2.data := mid_call he hSc hM1 e rfl hrsp (fun p hp ↦ hf.frm_wr (by decide) hp)
    (fun o h5 h6 hp ↦ hf.frm_off (o := 16) (n := 8) (by decide) h6 (.inr (by omega)) hp) fun i hi ↦ by
      refine e.post.2.2.2.1 _ fun h ↦ ?_
      obtain ⟨h7, h8, h9⟩ := hf.ws_byte (lock_in he hi)
      rcases h with h | h | (h | h) | h
      · exact h8 (.inl h)
      · exact h9 (scratch_ret hf.pre.1 (hf.call_scr hrsp hSc h).1)
      · obtain ⟨j, hj, h⟩ := inRange_off h
        rw [h, addr_add] at h9
        exact h9 (hf.frm_scr (by omega))
      · exact not_inBlks_nil h
      · exact not_isNone_of_isSome (hB.kept _ h7) h
  have hr2 : rspOf st2.data = frm 464 m0 + BitVec.ofNat 64 8 := h2.trans (by rw [hrsp])
  have h14 : reg st2.data .r14 = 8#64 := (e.post.1.1 .r14 rfl).trans ((hm.regs .r14 (.reg .rdx) rfl).trans
    (BitVec.eq_of_toNat_eq he.len))
  -- The key's bytes, one word each.
  have hbyte : ∀ (i : Nat) (hi : i < 8) (x : BitVec 64), x.toNat < 256 → byteOf x 0 = dbgProfKey[i]'hi →
      WordAt st2.data.dmem (frm 464 m0 + BitVec.ofNat 64 (16 + i)) 1 x.toNat := fun i hi x hx hb ↦
    wordAt_of_bytes (by simpa using hx) fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← addr_add, hcopy i hi, hb]
  -- The scan, to the call of the closure.
  refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 29)).toBitVec) hp hM2.body wins_nil w12 ⟨rfl, trivial⟩
    (h1.trans hpc1.2) (cutM (regs := (.r14, .lit 8) :: body) ⟨h14, mid_regs hM2 hr2⟩
      ⟨⟨_, _, rfl, rfl, hbyte 0 (by decide) 68#64 (by decide) (by decide)⟩,
        ⟨_, _, rfl, rfl, hbyte 1 (by decide) 66#64 (by decide) (by decide)⟩,
        ⟨_, _, rfl, rfl, hbyte 2 (by decide) 71#64 (by decide) (by decide)⟩,
        ⟨_, _, rfl, rfl, hbyte 3 (by decide) 95#64 (by decide) (by decide)⟩,
        ⟨_, _, rfl, rfl, hbyte 4 (by decide) 80#64 (by decide) (by decide)⟩,
        ⟨_, _, rfl, rfl, hbyte 5 (by decide) 82#64 (by decide) (by decide)⟩,
        ⟨_, _, rfl, rfl, hbyte 6 (by decide) 79#64 (by decide) (by decide)⟩,
        ⟨_, _, rfl, rfl, hbyte 7 (by decide) 70#64 (by decide) (by decide)⟩, trivial⟩)
    [(0, 0, 8), (0, 24, 25)] ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st3 hh hB3 hs3 ↦ ?_, trivial⟩
  obtain ⟨hm3, -, hpc3⟩ := hh
  dsimp only at hm3 hpc3
  have hr3 : rspOf st3.data = frm 464 m0 :=
    (hm3.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hdi3 : reg st3.data .rdi = frm 464 m0 + BitVec.ofNat 64 400 :=
    (hm3.regs .rdi (.ptr 0 400) rfl).trans (ptr_frm 400)
  have hsi3 : reg st3.data .rsi = frm 464 m0 + BitVec.ofNat 64 16 :=
    (hm3.regs .rsi (.ptr 0 16) rfl).trans (ptr_frm 16)
  have hM3 : Mid rt S σ0 m0 σ0 st3.data :=
    { body := hB3
      live := rfl
      rbp := (hm3.regs .rbp (.ptr 0 456) rfl).trans (ptr_frm 456)
      rbx := (hm3.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _)
      r13 := (hm3.regs .r13 (.reg .r13) rfl).trans hM2.r13
      df := hm3.df.trans hM2.df
      saved := fun q hq ↦ by
        have := saves_off hq
        exact hf.keep (lim := [(0, 0, 8), (0, 24, 25)]) hM2.body wins_nil ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩
          hs3 (List.all_eq_true.mpr fun x hx ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> exact Nat.ble_eq_true_of_le (by simp only; omega)) (by omega) (hM2.saved q hq)
      lock := lock_walk he hS' hM2.lock (by decide) hs3 }
  -- The key's copy: untouched, and its zero byte.
  have hzero : st3.data.dmem.get? (frm 464 m0 + BitVec.ofNat 64 16 + BitVec.ofNat 64 8) = some 0 := by
    have hw := word_written hm3 (r := 0) (o := 24) (n := 1) (b := frm 464 m0) (sz := 472) rfl (by decide) (v := .lit 0)
      (by decide +kernel) (by show (BitVec.ofNat 64 0).toNat < 256 ^ 1; decide)
    have := WordAt.bytes hw 0 (by decide)
    rw [addr_add]
    exact this.trans (congrArg some (show byteOf (BitVec.ofNat 64 0) 0 = 0 by decide))
  have hkey3 : BytesAt st3.data.dmem (reg st3.data .rsi) (dbgProfKey ++ [0]) := fun i hi ↦ by
    rw [hsi3]
    have hi : i < 9 := hi
    by_cases h8 : i < 8
    · rw [List.getElem_append_left (show i < dbgProfKey.length from h8)]
      refine (hs3 _ fun ⟨q, hq, b, sz, hb, h5, h6⟩ ↦ ?_).trans (hcopy i h8)
      have ha := hf.frm_at (o := 16 + i) (by omega)
      have ht := hf.frm_toNat
      rw [addr_add, ha] at h5 h6
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> cases hb <;> simp only at h5 h6 <;> omega
    · obtain rfl : i = 8 := by omega
      exact hzero
  have hg := closure_entry he (S1 := 48 + S0) (by omega) hM3 hr3 hdi3 hsi3 hzero
  have hst3 : st3 = ⟨st3.data, Kraken.label! getenv0Label⟩ := congrArg (Kraken.MachineState.mk st3.data) hpc3.1
  rw [hst3]
  exact Eventually.bind (Getenv.getenv0_noneR hpg hge (by decide) (Nat.le_refl _) hg hkey3) fun st4 h ↦
    from_closure hp he (by omega) hM3 hr3 hpc3.2 hdi3 h

/-- The result's last 16 bytes, of data memory that is neither the runtime's nor on the call's stack, are not written. -/
theorem Done.tail {st : MachineState} (h : Done rt S σ0 m0 st) {i : Nat} (hi : 16 ≤ i) (h32 : i < 32)
    (hc : CallerBytes σ0 S m0 (reg m0 .rdi) 32) :
    st.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, σ', e, -⟩ := h
  obtain ⟨h1, h2, h3⟩ := hc
  refine e.post.2.2.2.1 _ fun h ↦ ?_
  rcases h with h | h | (h | h) | h
  · exact (h3 i h32).1 h
  · refine (h3 i h32).2 ?_
    unfold scratch at h
    unfold scratchRet
    exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
  · unfold NoWrap at h2
    rw [Sym.inRange_iff (by omega), toNat_add_of_lt (by omega)] at h
    omega
  · exact not_inBlks_nil h
  · exact not_isNone_of_isSome (h1 i h32) h

/-- **`EnvVarDbgProfSpec` of the pinned code**, for a precondition that also has the GOT slots of `getenv` and `strlen`. -/
theorem envVar_of_pin (hp : NativeRustcX64.Placed code k)
    (hpg : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Getenv0.code kg) (hcpy : MemcpySpec S0)
    (hge : Getenv.GetenvUnsetSpec rt S0 (dbgProfKey ++ [0])) (hS : 512 + S0 ≤ S) (σ : RtState) :
    Spec (Kraken.label! envVarLabel)
      (fun m ↦ EnvVarPre rt S σ m ∧ ∀ l ∈ ["getenv", "strlen"], SlotOk σ S m l (wsL m))
      (fun m m' ↦ EnvVarPost rt S σ m m' ∧ m'.df = false) := by
  rintro m ⟨⟨hpre, hal, hdf, hdx, hkey, hknw, hks, hmap, hnw, hga, hres, hw, hlm, hln, hlg, hlo⟩, hsl⟩
  have hnw : (reg m .rdi).toNat + 32 ≤ 2 ^ 64 := hnw
  have h16 : NoWrap (reg m .rdi) 16 := by unfold NoWrap; omega
  have he : Entry rt S σ m :=
    { ok := ⟨⟨hpre, hdf, hal⟩, ⟨σ.live, .refl _⟩, fun _ h ↦ absurd h not_inBlks_nil⟩
      out := ⟨⟨fun i hi ↦ hmap i (by omega), h16, fun i hi ↦ hres i (by omega)⟩,
        fun l hl i hi h ↦ hga l hl i hi (Nat.lt_of_lt_of_le h (by decide))⟩
      lock := ⟨⟨hlm, hln, fun i hi ↦ ⟨(hlo i hi).2.1, (hlo i hi).1⟩⟩, hlg⟩
      apart := Or.symm (apart_of_off (by decide) (by decide) hln h16 fun i hi h ↦
        (hlo i hi).2.2 (.inl (Nat.lt_of_lt_of_le h (by decide))))
      free := hw
      len := hdx
      key := hkey
      keyNw := hknw
      keyOff := hks
      slots := hsl }
  refine (lookup hp hpg hcpy hge hS he).mono fun st ⟨h1, h2, σ', e, h3, _, h4, h5⟩ ↦ ⟨h1, h2, ⟨σ', ?_, e.noGift, h3,
    e.hole, h4, h5⟩, e.df⟩
  exact rtPost_mono e.post fun _ h ↦ h.elim id fun h ↦ absurd h not_inBlks_nil

#guard_axioms stores
#guard_axioms from_null
#guard_axioms lookup
#guard_axioms Done.tail
#guard_axioms envVar_of_pin

end

end

end ProverAsm.Runtime.EnvVar
