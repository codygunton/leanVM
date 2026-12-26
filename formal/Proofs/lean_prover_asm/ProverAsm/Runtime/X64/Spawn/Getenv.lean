module

public meta import ProverAsm.Runtime.X64.Spawn.Contract
public import Bridge.ProverX64V3Clmul.Code.Runtime.Getenv0
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.Getenv0
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Spawn.Kit
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `getenv`'s closure meets its contract

It takes `ENV_LOCK` for reading, asks the C library for the variable, copies the value into a block of its own, and
gives the lock back. With the lock free at the entry both contended paths are dead: the lock's word goes `0`, `1`, `0`,
so the first exchange succeeds and the release finds no waiter.

## The walks

Regions: `0` the frame, 48 bytes below the entry's RSP and the return address; `1` the result, 24 bytes; `2`
`ENV_LOCK`, 12 bytes; read only, `3` to `6` the GOT slots of `getenv`, `strlen`, `malloc` and `memcpy`. The cuts are the
calls' returns, `19`, `24`, `29` and `36`, and `60`, `64` and `72`: the lock contended, the lock with a waiter, and the
call of `handle_error`.
-/

namespace ProverAsm.Runtime.Spawn.Getenv

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff not_isNone_of_isSome isNone_of_kept)
open ProverX64V3Clmul.Runtime.Getenv0 (code jumpTargets)

@[expose] public section

/-- The regions' sizes. -/
def sizes : List Nat := [56, 24, 12, 8, 8, 8, 8]

/-- The regions' labels. -/
def labs : List (Label × Nat) :=
  [(envLockLabel, 2), (gotLabel "getenv", 3), (gotLabel "strlen", 4), (gotLabel "malloc", 5), (gotLabel "memcpy", 6)]

/-- The GOT slots. -/
def slots : List Write :=
  [⟨3, 0, 8, .label "getenv"⟩, ⟨4, 0, 8, .label "strlen"⟩, ⟨5, 0, 8, .label "malloc"⟩, ⟨6, 0, 8, .label "memcpy"⟩]

/-- A state with the known registers `regs`, `ENV_LOCK`'s word `v`. -/
def cut (v : Nat) (regs : List (Reg64 × Sym)) : SState :=
  { init sizes regs labs with known := ⟨2, 0, 4, .lit v⟩ :: slots, roRegions := [3, 4, 5, 6] }

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 40), (.rbx, .ptr 1 0)]

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [60] 0 (cut 0 [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)])
sym_walk w19 := run code jumpTargets [64] 19 (cut 1 body)
sym_walk w24 := run code jumpTargets [64] 24 (cut 1 body)
sym_walk w29 := run code jumpTargets [72] 29 (cut 1 body)
sym_walk w36 := run code jumpTargets [64] 36 (cut 1 body)
sym_walk w72 := run code jumpTargets [] 72 (cut 1 body)

@[expose] public section

/-- What the function writes of its caller's: the result, `ENV_LOCK`. -/
abbrev wsL [Kraken.Labels] (m0 : MachineData) : List Blk := [(reg m0 .rdi, 24), (envLock, 12)]

/-- What it only reads: the GOT slots. -/
abbrev rsL [Kraken.Labels] : List Blk :=
  [(gotAddr "getenv", 8), (gotAddr "strlen", 8), (gotAddr "malloc", 8), (gotAddr "memcpy", 8)]

/-- The caller's registers and the return address, by their place in the frame. -/
def saves (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(8, reg m0 .rbx), (16, reg m0 .r12), (24, reg m0 .r14), (32, reg m0 .r15), (40, reg m0 .rbp),
    (48, (retOf m0).toBitVec)]

/-- The contract's precondition. -/
structure Entry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  ok : CallOk rt S σ0 [] m0
  out : OutOk σ0 S m0 (reg m0 .rdi) 24
  lock : OutOk σ0 S m0 envLock 12
  apart : Apart (reg m0 .rdi) 24 envLock 12
  free : WordAt m0.dmem envLock 4 0
  key : KeyOk σ0 S m0 (reg m0 .rsi)
  slots : ∀ l ∈ ["getenv", "strlen"], SlotOk σ0 S m0 l (wsL m0)

/-- **A state of the body**, the lock taken, holding the blocks `L`. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState) (L : List Blk)
    (m : MachineData) : Prop where
  body : Body rt σ0 [] (Wr S (wsL m0) m0) σ0.live m0 σ L m
  rsp : reg m .rsp = frm 48 m0 + BitVec.ofNat 64 8
  rbp : reg m .rbp = frm 48 m0 + BitVec.ofNat 64 40
  rbx : reg m .rbx = reg m0 .rdi
  r13 : reg m .r13 = reg m0 .r13
  df : m.df = false
  saved : ∀ q ∈ saves m0, WordAt m.dmem (frm 48 m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat
  held : WordAt m.dmem envLock 4 1

/-- The stack of the function's callees and the return address it pushes for them. -/
def Low (S0 : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  (rspOf m0).toNat - 48 - S0 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 48 + 8

/-- The value's `n` bytes at `a`: readable, not the runtime's, off the callees' stack. -/
structure Src (S0 : Nat) (m0 : MachineData) (σ : RtState) (a : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  lt : n < 2 ^ 63
  map : Mapped m.dmem a (n + 1)
  nw : NoWrap a (n + 1)
  own : ∀ i < n + 1, ¬ σ.own (a + BitVec.ofNat 64 i)
  low : ∀ i < n + 1, ¬ Low S0 m0 (a + BitVec.ofNat 64 i)

/-- What the function's run reaches. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' blk,
    Eff rt S σ0 σ' (fun p ↦ InRange (reg m0 .rdi) 24 p ∨ InRange envLock 12 p) [] blk m0 st.data ∧
      WordAt st.data.dmem envLock 4 0 ∧ EnvValue st.data.dmem (reg m0 .rdi) blk) ∨ AtStop st

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S0 : Nat} {σ0 σ σ' : RtState} {L : List Blk} {m0 m m1 : MachineData}
  {a : BitVec 64} {n : Nat} {ret : BitVec 64}

theorem Entry.fn (he : Entry rt S σ0 m0) (hS : 48 ≤ S) : Fn rt S 48 σ0 [] (wsL m0) rsL m0 where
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
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(he.slots "getenv" (by simp)).2.1, Nat.zero_lt_succ _, offBlks_nil⟩
    · exact ⟨(he.slots "strlen" (by simp)).2.1, Nat.zero_lt_succ _, offBlks_nil⟩
    · exact ⟨(got_slot he.ok (l := "malloc") (by simp [runtimeSyms])).2.1, Nat.zero_lt_succ _, offBlks_nil⟩
    · exact ⟨(got_slot he.ok (l := "memcpy") (by simp [runtimeSyms])).2.1, Nat.zero_lt_succ _, offBlks_nil⟩
  wr := fun w hw r hr ↦ by
    have hg : ∀ l ∈ runtimeSyms, Apart w.1 w.2 (gotAddr l) 8 := fun l hl ↦ by
      have hc := (got_slot he.ok hl).2.1
      simp only [wsL, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact apart_got he.out (Nat.zero_lt_succ _) hc hl
      · exact apart_got he.lock (Nat.zero_lt_succ _) hc hl
    simp only [rsL, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (he.slots "getenv" (by simp)).2.2 w hw
    · exact (he.slots "strlen" (by simp)).2.2 w hw
    · exact hg "malloc" (by simp [runtimeSyms])
    · exact hg "memcpy" (by simp [runtimeSyms])

/-- **A walk's state**, the lock's word `v`. -/
theorem cutM (he : Entry rt S σ0 m0) (hS : 48 ≤ S) (hB : Body rt σ0 [] (Wr S (wsL m0) m0) σ0.live m0 σ L m) {v : Nat}
    (hv : WordAt m.dmem envLock 4 (BitVec.ofNat 64 v).toNat) {regs : List (Reg64 × Sym)}
    (hr : AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m)) regs) :
    Match (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m) (cut v regs) m := by
  have hf := he.fn hS
  have g1 := hf.rs_word hB (r := (gotAddr "getenv", 8)) (by simp) (o := 0) (by simp)
    (at0 (he.slots "getenv" (by simp)).1)
  have g2 := hf.rs_word hB (r := (gotAddr "strlen", 8)) (by simp) (o := 0) (by simp)
    (at0 (he.slots "strlen" (by simp)).1)
  have g3 := hf.rs_word hB (r := (gotAddr "malloc", 8)) (by simp) (o := 0) (by simp)
    (at0 (got_slot he.ok (l := "malloc") (by simp [runtimeSyms])).1)
  have g4 := hf.rs_word hB (r := (gotAddr "memcpy", 8)) (by simp) (o := 0) (by simp)
    (at0 (got_slot he.ok (l := "memcpy") (by simp [runtimeSyms])).1)
  exact cut_match (sizes := sizes) (labs := labs) (bounds := []) (aliases := []) (known := ⟨2, 0, 4, .lit v⟩ :: slots)
    (ro := [3, 4, 5, 6]) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ hr ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ trivial
    trivial ⟨⟨envLock, _, rfl, rfl, at0 hv⟩, ⟨_, _, rfl, rfl, g1⟩, ⟨_, _, rfl, rfl, g2⟩, ⟨_, _, rfl, rfl, g3⟩,
      ⟨_, _, rfl, rfl, g4⟩, trivial⟩

/-- The body's registers. -/
theorem mid_regs (hM : Mid rt S σ0 m0 σ L m) :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m)) body :=
  ⟨hM.rsp.trans (ptr_frm 8).symm, hM.rbp.trans (ptr_frm 40).symm, hM.rbx.trans (BitVec.add_zero _).symm, trivial⟩

omit [Kraken.Labels] in
/-- The places of the saved registers. -/
theorem saves_off {q : Nat × BitVec 64} (hq : q ∈ saves m0) : 8 ≤ q.1 ∧ q.1 + 8 ≤ 56 := by
  simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- A byte of `ENV_LOCK`, of the result. -/
theorem lock_in (he : Entry rt S σ0 m0) {i : Nat} (hi : i < 12) : InBlks (wsL m0) (envLock + BitVec.ofNat 64 i) :=
  ⟨(envLock, 12), by simp, inRange_at he.lock.1.2.1 hi⟩

/-- **The body at a call's leaf**, which wrote the return address only. -/
theorem call_step (he : Entry rt S σ0 m0) (hS : 48 ≤ S) (hM : Mid rt S σ0 m0 σ L m)
    (hs : SameOutside m.dmem m1.dmem (InLim (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m) [(0, 0, 8)])) :
    (∀ q ∈ saves m0, WordAt m1.dmem (frm 48 m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat) ∧ WordAt m1.dmem envLock 4 1 := by
  have hf := he.fn hS
  refine ⟨fun q hq ↦ ?_, hM.held.of_agree fun i hi ↦ hs _ fun hp ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := saves_off hq
    refine hf.keep (lim := [(0, 0, 8)]) hM.body wins_nil ⟨⟨_, rfl, rfl⟩, trivial⟩ hs
      (List.all_eq_true.mpr fun x hx ↦ ?_) (by omega)
      (hM.saved q hq)
    rw [List.mem_singleton] at hx
    subst hx
    exact Nat.ble_eq_true_of_le h1
  · exact (hf.ws_byte (lock_in he (by omega))).2.2 (hf.lim_frm (by decide) hp).2.2

omit [Kraken.Labels] in
/-- The value's bytes at a call's leaf. -/
theorem Src.step (h : Src S0 m0 σ a n m) (hk : Kept m.dmem m1.dmem) :
    Src S0 m0 σ a n m1 := ⟨h.lt, fun i hi ↦ hk _ (h.map i hi), h.nw, h.own, h.low⟩

/-- The value's bytes through a callee. -/
theorem Src.call {S' : Nat} {G : BitVec 64 → Prop} {gv : List Blk} (h : Src S0 m0 σ a n m)
    (e : Eff rt S' σ σ' G [] gv m m1) : Src S0 m0 σ' a n m1 :=
  ⟨h.lt, fun i hi ↦ e.post.1.2 _ (h.map i hi), h.nw, fun i hi ho ↦ (e.noGift _ ho).elim (h.own i hi)
    (not_isNone_of_isSome (h.map i hi)), h.low⟩

/-- The callee's stack and return address are `Low`. -/
theorem low_of_scr (he : Entry rt S σ0 m0) (hS : 48 + S0 ≤ S) (hr : rspOf m = frm 48 m0) {p : BitVec 64} :
    scratchRet m S0 p ↔ Low S0 m0 p := by
  have h1 := he.ok.1.1.1.1
  have h2 := he.ok.1.1.1.2.1
  have hf := (he.fn (by omega)).frm_toNat
  rw [scratchRet_iff (by rw [hr]; omega) (by rw [hr]; omega), hr, hf]
  rfl

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {L : List Blk} {m0 : MachineData} {a : BitVec 64}
  {n : Nat} {ret : BitVec 64}

/-- **The return** from a leaf of a walk that released the lock. -/
theorem ret_leaf (he : Entry rt S σ0 m0) (hS : 48 ≤ S) {m : MachineData} {st : MachineState} {Sy : SState}
    (hM : Mid rt S σ0 m0 σ L m) (hm : Match (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m) Sy st.data)
    (hB : Body rt σ0 [] (Wr S (wsL m0) m0) σ0.live m0 σ L st.data)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m)))
    (h1 : Sy.reg .rsp = some (.ptr 0 56)) (h2 : Sy.reg .rbx = some (.load 0 8 8))
    (h3 : Sy.reg .r12 = some (.load 0 16 8)) (h4 : Sy.reg .r14 = some (.load 0 24 8))
    (h5 : Sy.reg .r15 = some (.load 0 32 8)) (h6 : Sy.reg .rbp = some (.load 0 40 8))
    (h7 : Sy.reg .r13 = some (.reg .r13)) (hl : ∀ i < 4, findWrite 2 (0 + i) Sy.mem = some (.lit 0, i))
    (hv : EnvValue st.data.dmem (reg m0 .rdi) L) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have ld : ∀ q ∈ saves m0, (Sym.load 0 q.1 8).eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m) = q.2 := fun q hq ↦
    load_frm rfl (hM.saved q hq)
  have hlk := word_written hm (r := 2) (o := 0) (n := 4) (b := envLock) (sz := 12) rfl (by decide) (v := .lit 0) hl
    (by show (BitVec.ofNat 64 0).toNat < 256 ^ 4; decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hlk
  refine .done _ (.inl ⟨ret_pc rfl (hM.saved (48, (retOf m0).toBitVec) (by simp [saves])) hpc,
    ((hm.regs .rsp _ h1).trans (ptr_frm 56)).trans (frm_ret 48 m0), σ, L, ?_, hlk, hv⟩)
  refine (he.fn hS).eff hB (List.Perm.refl _) (List.Perm.refl _) (fun p ⟨b, hb, hp⟩ ↦ ?_) (fun r hr ↦ ?_)
    (hm.df.trans hM.df)
  · simp only [wsL, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact .inl hp
    · exact .inr hp
  · cases r <;> first
      | (cases hr; done)
      | exact (hm.regs .rbx _ h2).trans (ld (8, reg m0 .rbx) (by simp [saves]))
      | exact (hm.regs .r12 _ h3).trans (ld (16, reg m0 .r12) (by simp [saves]))
      | exact (hm.regs .r14 _ h4).trans (ld (24, reg m0 .r14) (by simp [saves]))
      | exact (hm.regs .r15 _ h5).trans (ld (32, reg m0 .r15) (by simp [saves]))
      | exact (hm.regs .rbp _ h6).trans (ld (40, reg m0 .rbp) (by simp [saves]))
      | exact (hm.regs .r13 _ h7).trans hM.r13

/-- A word of the result. -/
theorem out_word {m : MachineData} {st : MachineState} {Sy : SState}
    (hm : Match (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m) Sy st.data) {o : Nat} (ho : o + 8 ≤ 24) {v : Sym}
    (hw : ∀ i < 8, findWrite 1 (o + i) Sy.mem = some (v, i)) :
    WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8
      (v.eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret m)).toNat :=
  word_written hm (r := 1) (b := reg m0 .rdi) (sz := 24) rfl ho hw (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))

/-- **From `memcpy`'s return**: the value stored, the lock released. -/
theorem back36 (hp : Placed code k) (he : Entry rt S σ0 m0) (hS : 48 ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 36)) {q : BitVec 64} (hn : n < 2 ^ 63) (h0 : n ≠ 0)
    (hM : Mid rt S σ0 m0 σ [(q, n)] st.data) (h12 : reg st.data .r12 = q) (h14 : (reg st.data .r14).toNat = n) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := he.fn hS
  refine hf.step (vars := fun _ ↦ 0) (ret := 0) hp hM.body wins_nil w36 ⟨trivial, trivial⟩ hpc
    (cutM he hS hM.body (v := 1) hM.held (mid_regs hM)) [(1, 0, 24), (2, 0, 4)] ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩
    (by decide +kernel) ⟨fun st' hh hB _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have w0 := out_word hm (o := 0) (by decide) (v := .reg .r14) (by decide +kernel)
  have w8 := out_word hm (o := 8) (by decide) (v := .reg .r12) (by decide +kernel)
  have w16 := out_word hm (o := 16) (by decide) (v := .reg .r14) (by decide +kernel)
  have e14 : ((Sym.reg .r14).eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) 0 st.data)).toNat = n := h14
  have e12 : (Sym.reg .r12).eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) 0 st.data) = q := h12
  rw [e14] at w0 w16
  rw [e12] at w8
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  have hl := hB.at_.2.1.2.2 _ (hB.mem_live (List.mem_singleton_self _))
  exact ret_leaf he hS hM hm hB hpc' rfl rfl rfl rfl rfl rfl rfl (by decide +kernel)
    (.inr ⟨q, n, hn, (ite_eq_right h0).symm, ⟨w0, w8, w16, Nat.le_refl _⟩, hl.1, hl.2.1⟩)

/-- **From `malloc`'s return**: a stop, or the call of `memcpy`. -/
theorem back29 (hp : Placed code k) (hcpy : MemcpySpec S0) (he : Entry rt S σ0 m0) (hS : 48 + S0 ≤ S)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 29)) (h0 : n ≠ 0)
    (hM : Mid rt S σ0 m0 σ (if reg st.data .rax = 0 then [] else [(reg st.data .rax, n)]) st.data)
    (h14 : (reg st.data .r14).toNat = n) (h15 : reg st.data .r15 = a) (hsrc : Src S0 m0 σ a n st.data)
    (hap : reg st.data .rax ≠ 0 → ∀ i < n, ¬ InRange (reg st.data .rax) n (a + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 48 ≤ S := by omega
  have hf := he.fn hS'
  refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 36)).toBitVec) hp hM.body wins_nil w29
    ⟨trivial, rfl, trivial⟩ hpc (cutM he hS' hM.body (v := 1) hM.held (mid_regs hM)) [(0, 0, 8)]
    ⟨⟨_, rfl, rfl⟩, trivial⟩
    (by decide +kernel) ⟨fun st' hh hB hs ↦ ?_, fun st' hh hB hs ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc'⟩ := hh <;> dsimp only at hm hcd hpc'
  · -- `handle_error`.
    obtain ⟨-, hlk⟩ := call_step he hS' hM hs
    refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 76)).toBitVec) hp hB wins_nil w72 ⟨rfl, trivial⟩ hpc'
      (cutM he hS' hB (v := 1) hlk (regs := Getenv.body) ⟨hm.regs .rsp (.ptr 0 8) rfl, hm.regs .rbp (.ptr 0 40) rfl,
        hm.regs .rbx (.ptr 1 0) rfl, trivial⟩) [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
      ⟨fun st2 hh2 _ _ ↦ ?_, trivial⟩
    exact stop_done (l := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error") (by simp [stopEntries]) hh2.2.2.1
  -- `memcpy`.
  have hrax : reg st.data .rax ≠ 0 := fun h ↦ of_decide_eq_false (eq64.symm.trans hcd.1) (and64.trans h)
  rw [ite_eq_right hrax] at hM hB
  replace hap := hap hrax
  generalize hq : reg st.data .rax = q at hM hB hap hrax
  have hL : (q, n) ∈ [(q, n)] := List.mem_singleton_self _
  have hrsp : rspOf st'.data = frm 48 m0 := (hm.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hrdi : reg st'.data .rdi = q := (hm.regs .rdi (.reg .rax) rfl).trans hq
  have hrsi : reg st'.data .rsi = a := (hm.regs .rsi (.reg .r15) rfl).trans h15
  have hrdx : (reg st'.data .rdx).toNat = n := (congrArg BitVec.toNat (hm.regs .rdx (.reg .r14) rfl)).trans h14
  have hd := hm.df.trans hM.df
  obtain ⟨hsv, hlk⟩ := call_step he hS' hM hs
  have hok := hf.callOk hB hrsp hS (by decide) hd (tk := []) (L' := [(q, n)]) (List.Perm.refl _)
  have hst := hok.1.1.1
  have hcb := hB.blk hf.pre hf.take_off hrsp hS hL
  have hga : GotApart q n := hB.at_.2.2.2.1 _ (hB.mem_live hL)
  have hsrc' := hsrc.step (hm.kept_ro (env_wf hf hM.body wins_nil))
  have hnw := hsrc.nw
  have hpos : 0 < n := Nat.pos_of_ne_zero h0
  have hnwa : NoWrap a n := by unfold NoWrap at hnw ⊢; omega
  refine Eventually.bind (Spec.apply hcpy hpc'.1 (by
    refine ⟨?_, hst, hd⟩
    unfold MemcpyPre
    simp only [hrdi, hrsi, hrdx]
    refine ⟨StackOk.mono hst (Nat.zero_le _), hcb.1, fun i hi ↦ hsrc'.map i (by omega), hcb.2.1, hnwa,
      Or.symm (apart_of_off hpos hpos hnwa hcb.2.1 hap),
      Or.symm (apart_of_off (by decide) hpos hst.2.1 hcb.2.1 fun i hi hin ↦ ?_)⟩
    obtain ⟨j, hj, he'⟩ := inRange_off hin
    refine (hcb.2.2 j hj).2 (he' ▸ ?_)
    rw [scratchRet_iff hst.1 hst.2.1, toNat_add_of_lt (by have := hst.2.1; omega)]
    omega)) fun st2 ⟨h1, h2, h3, h4⟩ ↦ ?_
  have e := Eff.of_memcpy hok.1.1 h3 h4 (by rw [hrdi, hrdx]; exact hcb) (by rw [hrdi, hrdx]; exact hga)
  rw [hrdi, hrdx] at e
  have hz : ∀ p, InRange q n p → Zone σ0 [] m0 p := fun p hp ↦ hB.zone p ⟨_, hL, hp⟩
  have hB2 := hf.back hB e hrsp hS (L' := [(q, n)]) (List.Perm.refl _) fun p hp ↦ .inr ⟨_, hL, hp⟩
  have reg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st'.data r := e.post.1.1
  refine back36 hp he hS' (h1.trans hpc'.2) (q := q) hsrc.lt h0 ⟨hB2, ?_, ?_, ?_, ?_, h4, fun x hx ↦ ?_, ?_⟩ ?_ ?_
  · exact h2.trans (by rw [hrsp])
  · exact (reg2 .rbp rfl).trans ((hm.regs .rbp (.ptr 0 40) rfl).trans (ptr_frm 40))
  · exact (reg2 .rbx rfl).trans ((hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _))
  · exact (reg2 .r13 rfl).trans ((hm.regs .r13 (.reg .r13) rfl).trans hM.r13)
  · have := saves_off hx
    exact hf.call_frm hB e hrsp hS (L' := [(q, n)]) (List.Perm.refl _) (by omega)
      (fun i hi h ↦ hf.scr_zone (hf.frm_scr (by omega)) (hz _ h)) (hsv x hx)
  · exact hf.call_ws hB e hrsp hS (L' := [(q, n)]) (List.Perm.refl _) (fun i hi ↦ lock_in he (by omega))
      (fun i hi h ↦ (hf.ws_byte (lock_in he (by omega))).2.1 (hz _ h)) hlk
  · exact (reg2 .r12 rfl).trans ((hm.regs .r12 (.reg .rax) rfl).trans hq)
  · rw [reg2 .r14 rfl, show reg st'.data .r14 = _ from hm.regs .r14 (.reg .r14) rfl]
    exact h14

/-- **From `strlen`'s return**: an empty value, or the call of `malloc`. -/
theorem back24 (hp : Placed code k) (hmal : MallocSpec rt S0) (hcpy : MemcpySpec S0) (he : Entry rt S σ0 m0)
    (hS : 48 + S0 ≤ S) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 24)) (hM : Mid rt S σ0 m0 σ [] st.data)
    (hax : (reg st.data .rax).toNat = n) (h15 : reg st.data .r15 = a) (hsrc : Src S0 m0 σ a n st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 48 ≤ S := by omega
  have hf := he.fn hS'
  obtain ⟨ret, hret⟩ : ∃ r, r = (Host.addrOf (k + 29)).toBitVec := ⟨_, rfl⟩
  refine hf.step (vars := fun _ ↦ 0) (ret := ret) hp hM.body wins_nil w24
    ⟨trivial, hret, trivial⟩ hpc (cutM he hS' hM.body (v := 1) hM.held (mid_regs hM)) [(0, 0, 8), (1, 0, 24), (2, 0, 4)]
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB _ ↦ ?_, fun st' hh hB _ ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc'⟩ := hh <;> dsimp only at hm hcd hpc'
  · -- An empty value.
    have h0 : reg st.data .rax = 0#64 := and64.symm.trans (of_decide_eq_true (eq64.symm.trans hcd.1))
    have w0 := out_word hm (o := 0) (by decide) (v := .reg .rax) (by decide +kernel)
    have w8 := out_word hm (o := 8) (by decide) (v := .lit 1) (by decide +kernel)
    have w16 := out_word hm (o := 16) (by decide) (v := .reg .rax) (by decide +kernel)
    have e0 : ((Sym.reg .rax).eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0) ret st.data)).toNat = 0 :=
      congrArg BitVec.toNat h0
    rw [e0] at w0 w16
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    exact ret_leaf he hS' hM hm hB hpc' rfl rfl rfl rfl rfl rfl rfl (by decide +kernel)
      (.inr ⟨1#64, 0, by decide, rfl, ⟨w0, w8, w16, Nat.le_refl _⟩, fun _ h ↦ absurd h (Nat.not_lt_zero _),
        by unfold NoWrap; decide⟩)
  -- `malloc`.
  have hne : n ≠ 0 := fun h ↦ of_decide_eq_false (eq64.symm.trans hcd.1)
    (and64.trans (BitVec.eq_of_toNat_eq (hax.trans h)))
  have hs := leaf_same hf hM.body wins_nil hm (lim := [(0, 0, 8)]) (by decide +kernel)
  have hrsp : rspOf st'.data = frm 48 m0 := (hm.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hrdi : (reg st'.data .rdi).toNat = n := (congrArg BitVec.toNat (hm.regs .rdi (.reg .rax) rfl)).trans hax
  have hd := hm.df.trans hM.df
  obtain ⟨hsv, hlk⟩ := call_step he hS' hM hs
  have hok := hf.callOk hB hrsp hS (by decide) hd (tk := []) (L' := []) (List.Perm.refl _)
  have hsrc' := hsrc.step (hm.kept_ro (env_wf hf hM.body wins_nil))
  refine Eventually.bind (Spec.apply (hmal σ) hpc'.1 ⟨hok.1.1, by rw [hrdi]; omega, hd⟩)
    fun st2 ⟨h1, h2, ⟨σ1, ha⟩, h4⟩ ↦ ?_
  rw [hrdi] at ha
  have e := Eff.of_allocated ha h4
  have hB2 := hf.back hB e hrsp hS (L' := []) (List.Perm.refl _) fun _ h ↦ h.elim
  rw [List.append_nil] at hB2
  have reg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st'.data r := e.post.1.1
  refine back29 hp hcpy he hS (h1.trans hpc'.2) (n := n) (a := a) hne
    ⟨hB2, ?_, ?_, ?_, ?_, h4, fun x hx ↦ ?_, ?_⟩ ?_ ?_ (hsrc'.call e) fun h0 i hi hin ↦ ?_
  · exact h2.trans (by rw [hrsp])
  · exact (reg2 .rbp rfl).trans ((hm.regs .rbp (.ptr 0 40) rfl).trans (ptr_frm 40))
  · exact (reg2 .rbx rfl).trans ((hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _))
  · exact (reg2 .r13 rfl).trans ((hm.regs .r13 (.reg .r13) rfl).trans hM.r13)
  · have := saves_off hx
    exact hf.call_frm hB e hrsp hS (L' := []) (List.Perm.refl _) (by omega) (fun _ _ h ↦ h) (hsv x hx)
  · exact hf.call_ws hB e hrsp hS (L' := []) (List.Perm.refl _) (fun i hi ↦ lock_in he (by omega)) (fun _ _ h ↦ h) hlk
  · rw [reg2 .r14 rfl, show reg st'.data .r14 = _ from hm.regs .r14 (.reg .rax) rfl]
    exact hax
  · exact (reg2 .r15 rfl).trans ((hm.regs .r15 (.reg .r15) rfl).trans h15)
  · -- The new block is not the value: the value was mapped, and not the runtime's.
    obtain ⟨-, hH, -⟩ := ha.2.1.resolve_left fun h ↦ h0 h.1
    obtain ⟨j, hj, hq⟩ := inRange_off hin
    rcases (hH.2.2 j hj).1 with h | h | h
    · exact hsrc'.own i (by omega) (hq ▸ h)
    · exact not_isNone_of_isSome (hsrc'.map i (by omega)) (hq ▸ h)
    · exact h

/-- **From `getenv`'s return**: no value, or the call of `strlen`. -/
theorem back19 (hp : Placed code k) (hstr : StrlenSpec S0) (hmal : MallocSpec rt S0) (hcpy : MemcpySpec S0)
    (he : Entry rt S σ0 m0) (hS : 48 + S0 ≤ S) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 19))
    (hM : Mid rt S σ0 m0 σ [] st.data)
    (hr : reg st.data .rax = 0 ∨ ∃ n, StrAt st.data.dmem (reg st.data .rax) n ∧
      Src S0 m0 σ (reg st.data .rax) n st.data) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 48 ≤ S := by omega
  have hf := he.fn hS'
  obtain ⟨ret, hret⟩ : ∃ r, r = (Host.addrOf (k + 24)).toBitVec := ⟨_, rfl⟩
  refine hf.step (vars := fun _ ↦ 0) (ret := ret) hp hM.body wins_nil w19
    ⟨trivial, hret, trivial⟩ hpc (cutM he hS' hM.body (v := 1) hM.held (mid_regs hM)) [(0, 0, 8), (1, 0, 24), (2, 0, 4)]
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB _ ↦ ?_, fun st' hh hB _ ↦ ?_, trivial⟩ <;>
    obtain ⟨hm, hcd, hpc'⟩ := hh <;> dsimp only at hm hcd hpc'
  · -- No value.
    have w0 := out_word hm (o := 0) (by decide) (v := .lit 18446744073709551615) (by decide +kernel)
    have e0 : ((Sym.lit 18446744073709551615).eval (env 48 (wsL m0) [] rsL m0 (fun _ ↦ 0)
        ret st.data)).toNat = 2 ^ 64 - 1 := (BitVec.toNat_ofNat _ _).trans (by decide)
    rw [e0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    exact ret_leaf he hS' hM hm hB hpc' rfl rfl rfl rfl rfl rfl rfl (by decide +kernel) (.inl ⟨rfl, w0⟩)
  -- `strlen`.
  have hrax : reg st.data .rax ≠ 0 := fun h ↦ of_decide_eq_false (eq64.symm.trans hcd.1) (and64.trans h)
  obtain ⟨n, hs1, hsrc⟩ := hr.resolve_left hrax
  have hs := leaf_same hf hM.body wins_nil hm (lim := [(0, 0, 8)]) (by decide +kernel)
  have hrsp : rspOf st'.data = frm 48 m0 := (hm.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hrdi : reg st'.data .rdi = reg st.data .rax := hm.regs .rdi (.reg .rax) rfl
  have hd := hm.df.trans hM.df
  obtain ⟨hsv, hlk⟩ := call_step he hS' hM hs
  have hok := hf.callOk hB hrsp hS (by decide) hd (tk := []) (L' := []) (List.Perm.refl _)
  have hsrc' := hsrc.step (hm.kept_ro (env_wf hf hM.body wins_nil))
  have hsame : ∀ i < n + 1, st'.data.dmem.get? (reg st.data .rax + BitVec.ofNat 64 i) =
      st.data.dmem.get? (reg st.data .rax + BitVec.ofNat 64 i) := fun i hi ↦ hs _ fun hp ↦ by
    obtain ⟨h1, h2, -⟩ := hf.lim_frm (by decide) hp
    refine hsrc.low i hi ⟨by omega, by omega⟩
  refine Eventually.bind (Spec.apply (hstr n) hpc'.1 (by
    rw [hrdi]
    exact ⟨hok.1.1.1, hd, ⟨hsrc'.map, hs1.2.1, fun i hi ↦ by rw [hsame i (by omega)]; exact hs1.2.2.1 i hi,
      by rw [hsame n (by omega)]; exact hs1.2.2.2⟩, fun i hi h ↦ hsrc.low i hi ((low_of_scr he hS hrsp).mp h)⟩))
    fun st2 ⟨h1, h2, h3, h5, h4⟩ ↦ ?_
  have e := Eff.of_noEffect hok.1.1 h3 h4
  have hB2 := hf.back hB e hrsp hS (L' := []) (List.Perm.refl _) fun _ h ↦ h.elim
  have reg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st'.data r := e.post.1.1
  refine back24 hp hmal hcpy he hS (h1.trans hpc'.2) (n := n) (a := reg st.data .rax)
    ⟨hB2, ?_, ?_, ?_, ?_, h4, fun x hx ↦ ?_, ?_⟩ h5 ?_ (hsrc'.call e)
  · exact h2.trans (by rw [hrsp])
  · exact (reg2 .rbp rfl).trans ((hm.regs .rbp (.ptr 0 40) rfl).trans (ptr_frm 40))
  · exact (reg2 .rbx rfl).trans ((hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _))
  · exact (reg2 .r13 rfl).trans ((hm.regs .r13 (.reg .r13) rfl).trans hM.r13)
  · have := saves_off hx
    exact hf.call_frm hB e hrsp hS (L' := []) (List.Perm.refl _) (by omega) (fun _ _ h ↦ h) (hsv x hx)
  · exact hf.call_ws hB e hrsp hS (L' := []) (List.Perm.refl _) (fun i hi ↦ lock_in he (by omega)) (fun _ _ h ↦ h) hlk
  · exact (reg2 .r15 rfl).trans (hm.regs .r15 (.reg .rax) rfl)

/-- **`getenv`'s closure meets its contract**, with 48 bytes of stack besides its callees' `S0`. -/
theorem getenv0_spec (hp : Placed code k) (hge : GetenvSpec rt S0) (hstr : StrlenSpec S0) (hmal : MallocSpec rt S0)
    (hcpy : MemcpySpec S0) (hS : 48 + S0 ≤ S) : Getenv0Spec rt S := by
  rintro σ0 m0 ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [show Kraken.label! getenv0Label = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have he : Entry rt S σ0 m0 := ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hS' : 48 ≤ S := by omega
  have hf := he.fn hS'
  have hB0 : Body rt σ0 [] (Wr S (wsL m0) m0) σ0.live m0 σ0 [] m0 := Body.start hf.pre (List.Perm.refl _)
  have hlim : LimIn ((frm 48 m0, 48) :: (wsL m0 ++ [])) [(0, 0, 48), (2, 0, 4)] :=
    ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩
  refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 19)).toBitVec) hp hB0 wins_nil wEntry ⟨rfl, trivial⟩ rfl
    (cutM he hS' hB0 (v := 0) h5 (regs := [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)])
      ⟨((ptr_frm 48).trans (frm_top 48 m0)).symm, (BitVec.add_zero _).symm, trivial⟩)
    [(0, 0, 48), (2, 0, 4)] hlim (by decide +kernel) ⟨fun st' hh hB hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hrsp : rspOf st'.data = frm 48 m0 := (hm.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hrdi : reg st'.data .rdi = reg m0 .rsi := hm.regs .rdi (.reg .rsi) rfl
  have hd := hm.df.trans h1.1.2.1
  have hok := hf.callOk hB hrsp hS (by decide) hd (tk := []) (L' := []) (List.Perm.refl _)
  have pushed : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 56 → (∀ i < 8, findWrite 0 (o + i) wEntry.S0.mem = some (.reg r, i)) →
      WordAt st'.data.dmem (frm 48 m0 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat := fun o r ho hw ↦
    word_written hm (r := 0) (b := frm 48 m0) (sz := 56) rfl ho (v := .reg r) hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have hsv : ∀ q ∈ saves m0, WordAt st'.data.dmem (frm 48 m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat := fun q hq ↦ by
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pushed 8 .rbx (by decide) (by decide +kernel)
    · exact pushed 16 .r12 (by decide) (by decide +kernel)
    · exact pushed 24 .r14 (by decide) (by decide +kernel)
    · exact pushed 32 .r15 (by decide) (by decide +kernel)
    · exact pushed 40 .rbp (by decide) (by decide +kernel)
    · exact hf.keep hB0 wins_nil hlim hs rfl (Nat.le_refl _) hf.ret_word
  have hlk := word_written hm (r := 2) (o := 0) (n := 4) (b := envLock) (sz := 12) rfl (by decide) (v := .lit 1)
    (by decide +kernel) (by show (BitVec.ofNat 64 1).toNat < 256 ^ 4; decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hlk
  -- The key, untouched.
  have hkey : CStrAt σ0 S0 st'.data (reg st'.data .rdi) := by
    rw [hrdi]
    obtain ⟨n, hc, hz, ho⟩ := h6
    refine ⟨n, hB.callerBytes hf.pre hrsp hS hc fun _ _ ↦ not_inBlks_nil, (hs _ fun hp ↦ ?_).trans hz⟩
    obtain ⟨q, hq, b, sz, hb, h8, h9⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> cases hb <;> simp only at h8 h9
    · refine (hc.2.2 n (by omega)).2 ?_
      have hf' := hf.frm_toNat
      have hf0 := hf.pre.1.1
      rw [scratchRet_iff hf.pre.1.1 hf.pre.1.2.1]
      omega
    · refine ho n (by omega) ?_
      rw [Sym.inRange_iff h3.1.2.1]
      omega
  refine Eventually.bind (Spec.apply (hge σ0) hpc'.1 ⟨hok.1, hkey⟩)
    fun st2 ⟨h8, h9, ⟨σ1, h10, h11, h12, h13, h14⟩, h15⟩ ↦ ?_
  have e := Eff.of_same h10 h11 h12 h13 h15
  have hB2 := hf.back hB e hrsp hS (L' := []) (List.Perm.refl _) fun _ h ↦ h.elim
  have reg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st'.data r := e.post.1.1
  refine back19 hp hstr hmal hcpy he hS (h8.trans hpc'.2) ⟨hB2, ?_, ?_, ?_, ?_, h15, fun x hx ↦ ?_, ?_⟩
    (h14.imp id fun ⟨n, hn, h16, h17⟩ ↦ ⟨n, h16, hn, h16.1, h16.2.1, fun i hi ↦ (h17 i hi).1,
      fun i hi h ↦ (h17 i hi).2 ((low_of_scr he hS hrsp).mpr h)⟩)
  · exact h9.trans (by rw [hrsp])
  · exact (reg2 .rbp rfl).trans ((hm.regs .rbp (.ptr 0 40) rfl).trans (ptr_frm 40))
  · exact (reg2 .rbx rfl).trans ((hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _))
  · exact (reg2 .r13 rfl).trans (hm.regs .r13 (.reg .r13) rfl)
  · have := saves_off hx
    exact hf.call_frm hB e hrsp hS (L' := []) (List.Perm.refl _) (by omega) (fun _ _ h ↦ h) (hsv x hx)
  · exact hf.call_ws hB e hrsp hS (L' := []) (List.Perm.refl _) (fun i hi ↦ lock_in he (by omega)) (fun _ _ h ↦ h) hlk

#guard_axioms getenv0_spec

end

end

end ProverAsm.Runtime.Spawn.Getenv
