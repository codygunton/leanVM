module

public import ProverX64V3Clmul.Runtime.Threads.Start.Access
public import ProverX64V3Clmul.Runtime.Threads.WalkLib
public import ProverX64V3Clmul.Runtime.Threads.Start.ThreadStart
public import ProverX64V3Clmul.Runtime.Threads.Start.LazyInit
public import ProverX64V3Clmul.Runtime.Threads.Start.Walks
public import ProverX64V3Clmul.Runtime.Threads.Start.Hooks
public import ProverX64V3Clmul.Runtime.Threads.Start.OnceWalks
public import ProverAsm.Runtime.X64.PoolInit.Kit
public meta import Elf.X64.Sym.WalkCmd
import all ProverX64V3Clmul.Runtime.Threads.Start.ThreadStart
import all ProverX64V3Clmul.Runtime.Threads.Start.LazyInit
import all ProverX64V3Clmul.Runtime.Threads.Start.Walks
import all ProverX64V3Clmul.Runtime.Threads.Start.Hooks

/-!
# The start's calls of the C library, the call instruction itself (threads, a thread's start)

A walk of the start is cut at each call of the C library, before the call instruction. The call is then two steps: the
instruction, which pushes the return address into the frame and jumps to the function's label (here), and the call by
its contract (`Start/LibCall.lean`'s `stepAt_start`, `stepAt_free`, `Site.stepAt_mem`, `stepAt_tls`).

`got_call`: at a `callq *l@GOTPCREL(%rip)` of any function placed at `k`, at its directive `i`, the frame the `n` bytes
at `b` with RSP `b + o` (`8 ≤ o`), the GOT slot of `l` holding `l`'s address: one step, reading the frame and the slot
and writing only the frame's 8 bytes below RSP, to `l`'s label with the return address `i + 1`, RSP 8 lower, every other
register kept. `plt_call` is the same for a direct `callq l@PLT` (or any direct call), reading only the frame, and
`reg_call` for `callq *%r` (to the register's address). The sites are checked by one walk each (`cGot`, `cPlt`):

- `thread_start` (frame `TAt`'s 88 bytes at `fb`, RSP `fb + 8`): `__tls_get_addr@PLT` 14, `pthread_setspecific` 29
  and 93, `memcpy` 49, `pthread_self` 53, `pthread_setname_np` 56, `free` 66, and the direct calls of
  `key::unix::fail` 97 and `LazyKey::lazy_init` 90;
- `lazy_init` (RSP `fb`: the 56 bytes at `fb - 8`, RSP 8 above their base): `pthread_key_create` 8 and 17,
  `pthread_key_delete` 22 and 33;
- the pool loop's head (RSP `fsp`: the 136 bytes at `fsp - 8`): `__tls_get_addr@PLT` 11;
- the spawn hooks (RSP `fb`: the 120 bytes at `fb - 8`): `__tls_get_addr@PLT` 13, `SpawnHooks::drop` 23, the
  hooks' `drop_glue` 72;
- futex `Once::call` (RSP `fb`: the 120 bytes at `fb - 8`): the futex wait `callq *%r14` 62 (R14 `syscall`),
  `callq *%r15` 65 (R15 `__errno_location`), the futex wake through `syscall`'s slot 86.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime

@[expose] public section

/-- At a call through `l`'s GOT slot: region 0 the frame (`n` bytes, RSP `o` above its base); region 1 the slot, read
only, holding `l`'s address. -/
def cGot (l : Label) (n o : Nat) : SState :=
  ({ init [n, 8] [(.rsp, .ptr 0 o)] [] [] [(.label (l ++ "@GOTPCREL"), 1, 0)] with roRegions := [1] }).withKnownBytes
    1 0 8 (.label l)

/-- At a direct call: the frame alone (`n` bytes, RSP `o` above its base). -/
def cPlt (n o : Nat) : SState := init [n] [(.rsp, .ptr 0 o)]

/-- The environment of a call through a GOT slot: the frame at `b`, the slot (read only), the return address the
directive after the call. -/
abbrev envG [Host] (k i : Nat) (b : BitVec 64) (n : Nat) (l : Label) (u : MachineData) : Env :=
  { Env.ofMachine u [(b, n), (gotAddr l, 8)] (fun _ ↦ 0) (Host.addrOf (k + (i + 1))).toBitVec with roRegions := [1] }

/-- The environment of a direct call: the frame at `b`. -/
abbrev envP [Host] (k i : Nat) (b : BitVec 64) (n : Nat) (u : MachineData) : Env :=
  Env.ofMachine u [(b, n)] (fun _ ↦ 0) (Host.addrOf (k + (i + 1))).toBitVec

/-- What a call's leaf is: at `l` with the return address `i + 1`, RSP the frame's place `o - 8`, the return address
its one write there, every other register kept. -/
structure CallLeaf (S : SState) (o : Nat) : Prop where
  rsp : S.reg .rsp = some (.ptr 0 ((o - 8 : Nat) : Int))
  regs : ∀ r, r ≠ .rsp → S.reg r = some (.reg r)
  mem : S.mem = [⟨0, o - 8, 8, .retAddr⟩]

end

public section

section
variable [Host] {code : List Directive} {jt : List (Nat × Nat)} {k i : Nat} {b : BitVec 64} {n o : Nat}

/-- **A call's end** from its leaf: the label, the return address, RSP 8 lower, every other register and the direction
flag kept, and no byte changed but the return address's 8 (outside the frame, and in the frame below `o - 8` and from
`o` on). -/
theorem callLeaf_end {E : Env} (hE : E.regions[0]? = some (b, n)) (hb : E.base 0 = b) {S : SState} (hc : CallLeaf S o) (ho : 8 ≤ o)
    {u st : MachineState} (hru : ∀ r, E.regs r = reg u.data r) (hdu : E.df = u.data.df)
    (hmu : ∀ j < n, E.mem0.get? (b + BitVec.ofNat 64 j) = u.data.dmem.get? (b + BitVec.ofNat 64 j))
    (hsp : rspOf u.data = b + BitVec.ofNat 64 o) (hs : Match E S st.data) :
    rspOf st.data = rspOf u.data - 8#64 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧
      ∀ j < n, (j < o - 8 ∨ o ≤ j) → st.data.dmem.get? (b + BitVec.ofNat 64 j) =
        u.data.dmem.get? (b + BitVec.ofNat 64 j) := by
  refine ⟨?_, fun r hr ↦ (hs.regs r _ (hc.regs r hr)).trans (hru r), hs.df.trans hdu, fun j hj hj' ↦ ?_⟩
  · refine (hs.regs .rsp _ hc.rsp).trans ?_
    rw [hsp]
    show E.base 0 + BitVec.ofInt 64 ((o - 8 : Nat) : Int) = _
    rw [hb, BitVec.ofInt_natCast, show o = (o - 8) + 8 by omega, BitVec.ofNat_add]
    simp only [Nat.add_sub_cancel]
    rw [← BitVec.add_assoc, BitVec.add_sub_cancel]
  · rw [hs.mem 0 b n hE j hj, hc.mem]
    have hnot : ¬ (True ∧ o - 8 ≤ j ∧ j < o - 8 + 8) := by omega
    simp only [memByte, findWrite]
    simp only [hnot, ↓reduceIte]
    exact hmu j hj

theorem envG_wf {u : MachineData} {l : Label} (hf : Mapped u.dmem b n) (hnw : NoWrap b n)
    (hg : Mapped u.dmem (gotAddr l) 8) (hgn : NoWrap (gotAddr l) 8) (hap : Apart b n (gotAddr l) 8) :
    (envG k i b n l u).WFRo :=
  Env.wf_of_ro ⟨⟨hf, hnw⟩, ⟨hg, hgn⟩, trivial⟩ fun r r' b₁ b₂ n₁ n₂ hro hne hb hb' ↦ by
    match r, r', hb, hb' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hb, hb' => cases hb; cases hb'; exact hap
    | 0, _ + 2, _, hb' => simp at hb'
    | 1, _, _, _ => exact absurd (List.mem_singleton_self 1) hro
    | _ + 2, _, hb, _ => simp at hb

/-- **A call through `l`'s GOT slot, its step at a place `Ok`** (`callq *l@GOTPCREL(%rip)` at directive `i`, the walk
with the cuts `cuts` (`i + 1` among them, not `i`) from `cGot l n o` a single `CallLeaf`; every directive of the code
that is not a cut a place of `Ok`): one step that reads the frame and the slot and writes only the frame, to `l`'s
label with the return address `i + 1` (`retOf`), RSP 8 lower, every other register and the direction flag kept, and no
byte changed but the return address's 8. -/
theorem got_callOk {Ok : Int64 → Prop} {l : Label} {S' : SState} {cuts : List Nat} (hp : Placed code k)
    (hw : run code jt cuts i (cGot l n o) = some [⟨[], S', .call l (i + 1)⟩]) (hc : CallLeaf S' o) (ho : 8 ≤ o)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hsp : rspOf u.data = b + BitVec.ofNat 64 o)
    (hf : Mapped u.data.dmem b n) (hnw : NoWrap b n)
    (hslot : WordAt u.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hg : Mapped u.data.dmem (gotAddr l) 8) (hgn : NoWrap (gotAddr l) 8) (hap : Apart b n (gotAddr l) 8)
    (hok : ∀ j, j ∉ cuts → j < code.length → Ok (Host.addrOf (k + j))) (hi : i ∉ cuts := by decide) :
    Eventually (fun s P ↦ step1Acc (fun q ↦ InRange b n q ∨ InRange (gotAddr l) 8 q) (InRange b n) Host.exe s P ∧
      Ok s.pc) (fun st ↦
      st.pc = Kraken.label! l ∧ retOf st.data = Host.addrOf (k + (i + 1)) ∧
      rspOf st.data = rspOf u.data - 8#64 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ SameOutside u.data.dmem st.data.dmem (InRange b n) ∧
      (∀ j < n, (j < o - 8 ∨ o ≤ j) → st.data.dmem.get? (b + BitVec.ofNat 64 j) =
        u.data.dmem.get? (b + BitVec.ofNat 64 j)) ∧ Mapped st.data.dmem b n) u := by
  have hwf := envG_wf (k := k) (i := i) hf hnw hg hgn hap
  have hm0 : Match (envG k i b n l u.data) ({ init [n, 8] [(.rsp, .ptr 0 o)] [] []
      [(.label (l ++ "@GOTPCREL"), 1, 0)] with roRegions := [1] }) u.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨by
        show rspOf u.data = b + BitVec.ofInt 64 (o : Int)
        rw [hsp, BitVec.ofInt_natCast], trivial⟩ trivial trivial ⟨by
      show (Kraken.label! (l ++ "@GOTPCREL")).toBitVec = gotAddr l + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]; rfl, trivial⟩
  have hm : Match (envG k i b n l u.data) (cGot l n o) u.data := hm0.withKnownBytes
    (ProverAsm.Runtime.X64.PoolInit.known_word (x := (Kraken.label! l).toBitVec.toNat)
      (show WordAt u.data.dmem (gotAddr l + 0#64) 8 _ by rw [BitVec.add_zero]; exact hslot) (by decide)
      (by simp [Sym.eval]))
  have hn : n ≤ 2 ^ 64 := by unfold NoWrap at hnw; omega
  refine (eventually_keepOk (walkOk (C := (· ∉ cuts)) (Q := fun st ↦
      (st.pc = Kraken.label! l ∧ retOf st.data = Host.addrOf (k + (i + 1))) ∧ Match (envG k i b n l u.data) S' st.data)
    hp hw hwf (fun r b' n' hb j hj ↦ ?_) (fun r b' n' hb hro j hj ↦ ?_) hpc hm ⟨rfl, trivial⟩
    ⟨fun st ⟨hs, _, hq⟩ ↦ .done st ⟨hq, hs⟩, trivial⟩ (fun _ h ↦ h) hok hi)).monoR
    fun st ⟨⟨⟨hq1, hq2⟩, hs⟩, hso⟩ ↦ ⟨hq1, hq2, ?_⟩
  · match r, hb with
    | 0, hb => cases hb; exact .inl (LibcWitness.inRange_ofNat hj hn)
    | 1, hb => cases hb; exact .inr (LibcWitness.inRange_ofNat hj (by decide))
    | _ + 2, hb => simp at hb
  · match r, hb with
    | 0, hb => cases hb; exact LibcWitness.inRange_ofNat hj hn
    | 1, _ => exact absurd (List.mem_singleton_self 1) hro
    | _ + 2, hb => simp at hb
  · obtain ⟨h1, h2, h3, h4⟩ := callLeaf_end (E := envG k i b n l u.data) rfl rfl hc ho (fun _ ↦ rfl) rfl
      (fun _ _ ↦ rfl) hsp hs
    exact ⟨h1, h2, h3, hso, h4, fun j hj ↦ hs.kept_ro hwf _ (hf j hj)⟩

/-- **A call through `l`'s GOT slot** (`got_callOk` at the program's places). -/
theorem got_call {l : Label} {S' : SState} {cuts : List Nat} (hp : Placed code k)
    (hw : run code jt cuts i (cGot l n o) = some [⟨[], S', .call l (i + 1)⟩]) (hc : CallLeaf S' o) (ho : 8 ≤ o)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hsp : rspOf u.data = b + BitVec.ofNat 64 o)
    (hf : Mapped u.data.dmem b n) (hnw : NoWrap b n)
    (hslot : WordAt u.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hg : Mapped u.data.dmem (gotAddr l) 8) (hgn : NoWrap (gotAddr l) 8) (hap : Apart b n (gotAddr l) 8)
    (hi : i ∉ cuts := by decide) :
    Eventually (step1AccP (fun q ↦ InRange b n q ∨ InRange (gotAddr l) 8 q) (InRange b n)) (fun st ↦
      st.pc = Kraken.label! l ∧ retOf st.data = Host.addrOf (k + (i + 1)) ∧
      rspOf st.data = rspOf u.data - 8#64 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ SameOutside u.data.dmem st.data.dmem (InRange b n) ∧
      (∀ j < n, (j < o - 8 ∨ o ≤ j) → st.data.dmem.get? (b + BitVec.ofNat 64 j) =
        u.data.dmem.get? (b + BitVec.ofNat 64 j)) ∧ Mapped st.data.dmem b n) u :=
  got_callOk hp hw hc ho hpc hsp hf hnw hslot hg hgn hap (fun _ _ hj ↦ progPc_of hp hj) hi

/-- **A direct call, its step at a place `Ok`** (`callq l@PLT`, or any direct call, at directive `i`, the walk with the
cuts `cuts` (`i + 1` among them, not `i`) from `cPlt n o` a single `CallLeaf`; every directive of the code that is not
a cut a place of `Ok`): one step on the frame alone, to `l`'s label with the return address `i + 1`, RSP 8 lower,
every other register and the direction flag kept, and no byte changed but the return address's 8. -/
theorem plt_callOk {Ok : Int64 → Prop} {l : Label} {S' : SState} {cuts : List Nat} (hp : Placed code k)
    (hw : run code jt cuts i (cPlt n o) = some [⟨[], S', .call l (i + 1)⟩]) (hc : CallLeaf S' o) (ho : 8 ≤ o)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hsp : rspOf u.data = b + BitVec.ofNat 64 o)
    (hf : Mapped u.data.dmem b n) (hnw : NoWrap b n)
    (hok : ∀ j, j ∉ cuts → j < code.length → Ok (Host.addrOf (k + j))) (hi : i ∉ cuts := by decide) :
    Eventually (fun s P ↦ step1Acc (InRange b n) (InRange b n) Host.exe s P ∧ Ok s.pc) (fun st ↦
      st.pc = Kraken.label! l ∧ retOf st.data = Host.addrOf (k + (i + 1)) ∧
      rspOf st.data = rspOf u.data - 8#64 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ SameOutside u.data.dmem st.data.dmem (InRange b n) ∧
      (∀ j < n, (j < o - 8 ∨ o ≤ j) → st.data.dmem.get? (b + BitVec.ofNat 64 j) =
        u.data.dmem.get? (b + BitVec.ofNat 64 j)) ∧ Mapped st.data.dmem b n) u := by
  have hn : n ≤ 2 ^ 64 := by unfold NoWrap at hnw; omega
  have hwf := (envF_wf hf hnw (Host.addrOf (k + (i + 1))).toBitVec).toWFRo
  have hm : Match (envP k i b n u.data) (cPlt n o) u.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf u.data = b + BitVec.ofInt 64 (o : Int)
      rw [hsp, BitVec.ofInt_natCast], trivial⟩ trivial trivial trivial
  refine (eventually_keepOk (walkOk (C := (· ∉ cuts)) (Q := fun st ↦
      (st.pc = Kraken.label! l ∧ retOf st.data = Host.addrOf (k + (i + 1))) ∧ Match (envP k i b n u.data) S' st.data)
    hp hw hwf (envF_in hn) (fun r b n h _ ↦ envF_in hn r b n h) hpc hm ⟨rfl, trivial⟩
    ⟨fun st ⟨hs, _, hq⟩ ↦ .done st ⟨hq, hs⟩, trivial⟩ (fun _ h ↦ h) hok hi)).monoR
    fun st ⟨⟨⟨hq1, hq2⟩, hs⟩, hso⟩ ↦ ⟨hq1, hq2, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := callLeaf_end (E := envP k i b n u.data) rfl rfl hc ho (fun _ ↦ rfl) rfl
    (fun _ _ ↦ rfl) hsp hs
  exact ⟨h1, h2, h3, hso, h4, fun j hj ↦ hs.kept_ro hwf _ (hf j hj)⟩

/-- **A direct call** (`plt_callOk` at the program's places). -/
theorem plt_call {l : Label} {S' : SState} {cuts : List Nat} (hp : Placed code k)
    (hw : run code jt cuts i (cPlt n o) = some [⟨[], S', .call l (i + 1)⟩]) (hc : CallLeaf S' o) (ho : 8 ≤ o)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hsp : rspOf u.data = b + BitVec.ofNat 64 o)
    (hf : Mapped u.data.dmem b n) (hnw : NoWrap b n) (hi : i ∉ cuts := by decide) :
    Eventually (step1AccP (InRange b n) (InRange b n)) (fun st ↦
      st.pc = Kraken.label! l ∧ retOf st.data = Host.addrOf (k + (i + 1)) ∧
      rspOf st.data = rspOf u.data - 8#64 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ SameOutside u.data.dmem st.data.dmem (InRange b n) ∧
      (∀ j < n, (j < o - 8 ∨ o ≤ j) → st.data.dmem.get? (b + BitVec.ofNat 64 j) =
        u.data.dmem.get? (b + BitVec.ofNat 64 j)) ∧ Mapped st.data.dmem b n) u :=
  plt_callOk hp hw hc ho hpc hsp hf hnw (fun _ _ hj ↦ progPc_of hp hj) hi

/-- **A call through a register** (`callq *%r` at directive `i`, the walk from `cPlt n o` a single `CallLeaf` at
`.callAt (.reg r) (i + 1)`): one step on the frame alone, to the register's address with the return address `i + 1`,
RSP 8 lower, every other register and the direction flag kept, and no byte changed but the return address's 8. -/
theorem reg_call {r : Reg64} {S' : SState} (hp : Placed code k)
    (hw : run code jt [i + 1] i (cPlt n o) = some [⟨[], S', .callAt (.reg r) (i + 1)⟩]) (hc : CallLeaf S' o)
    (ho : 8 ≤ o) {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hsp : rspOf u.data = b + BitVec.ofNat 64 o)
    (hf : Mapped u.data.dmem b n) (hnw : NoWrap b n) :
    Eventually (step1Acc (InRange b n) (InRange b n) Host.exe) (fun st ↦
      st.pc = Int64.ofBitVec (reg u.data r) ∧ retOf st.data = Host.addrOf (k + (i + 1)) ∧
      rspOf st.data = rspOf u.data - 8#64 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ SameOutside u.data.dmem st.data.dmem (InRange b n) ∧
      (∀ j < n, (j < o - 8 ∨ o ≤ j) → st.data.dmem.get? (b + BitVec.ofNat 64 j) =
        u.data.dmem.get? (b + BitVec.ofNat 64 j)) ∧ Mapped st.data.dmem b n) u := by
  have hn : n ≤ 2 ^ 64 := by unfold NoWrap at hnw; omega
  have hm : Match (envP k i b n u.data) (cPlt n o) u.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf u.data = b + BitVec.ofInt 64 (o : Int)
      rw [hsp, BitVec.ofInt_natCast], trivial⟩ trivial trivial trivial
  refine (eventually_keep (walk_thenAcc (R := fun st ↦ (st.pc = Int64.ofBitVec ((Sym.reg r).eval (envP k i b n u.data))
      ∧ retOf st.data = Host.addrOf (k + (i + 1))) ∧ Match (envP k i b n u.data) S' st.data) hp hw
    (envF_wf hf hnw (Host.addrOf (k + (i + 1))).toBitVec).toWFRo
    ⟨rfl, trivial⟩ (envF_in hn) (fun r b n h _ ↦ envF_in hn r b n h) hpc hm
    ⟨fun st ⟨hs, _, hq⟩ ↦ .done st ⟨hq, hs⟩, trivial⟩)).monoR fun st ⟨⟨⟨hq1, hq2⟩, hs⟩, hso⟩ ↦ ⟨hq1, hq2, ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := callLeaf_end (E := envP k i b n u.data) rfl rfl hc ho (fun _ ↦ rfl) rfl
    (fun _ _ ↦ rfl) hsp hs
  exact ⟨h1, h2, h3, hso, h4, fun j hj ↦ hs.kept_ro (envF_wf hf hnw (Host.addrOf (k + (i + 1))).toBitVec).toWFRo _
    (hf j hj)⟩

end

end

set_option Elab.async false

/-! The call sites, one walk each. -/

sym_walk tsTls14 := run ThreadStart.code ThreadStart.jumpTargets (15 :: ThreadStart.tOff) 14 (cPlt 88 8)
sym_walk tsSpec29 := run ThreadStart.code ThreadStart.jumpTargets (30 :: ThreadStart.tOff) 29
  (cGot "pthread_setspecific" 88 8)
sym_walk tsMem49 := run ThreadStart.code ThreadStart.jumpTargets (50 :: ThreadStart.tOff) 49 (cGot "memcpy" 88 8)
sym_walk tsSelf53 := run ThreadStart.code ThreadStart.jumpTargets (54 :: ThreadStart.tOff) 53
  (cGot "pthread_self" 88 8)
sym_walk tsName56 := run ThreadStart.code ThreadStart.jumpTargets (57 :: ThreadStart.tOff) 56
  (cGot "pthread_setname_np" 88 8)
sym_walk tsFree66 := run ThreadStart.code ThreadStart.jumpTargets (67 :: ThreadStart.tOff) 66 (cGot "free" 88 8)
sym_walk tsSpec93 := run ThreadStart.code ThreadStart.jumpTargets (94 :: ThreadStart.tOff) 93
  (cGot "pthread_setspecific" 88 8)
sym_walk lzMake8 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets [9] 8 (cGot "pthread_key_create" 56 8)
sym_walk lzMake17 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets [18] 17 (cGot "pthread_key_create" 56 8)
sym_walk lzDel22 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets [23] 22 (cGot "pthread_key_delete" 56 8)
sym_walk lzDel33 := run LazyKeyLazyInit.code LazyKeyLazyInit.jumpTargets [34] 33 (cGot "pthread_key_delete" 56 8)
sym_walk hdTls11 := run ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code
  ProverX64V3Clmul.Pool.Closure0Closure1Closure12.jumpTargets (12 :: hOff) 11 (cPlt 136 8)
sym_walk hkTls13 := run ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code
  ProverX64V3Clmul.Pool.Closure0Closure1Closure0.jumpTargets [14] 13 (cPlt 120 8)
sym_walk hkDrop23 := run ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code
  ProverX64V3Clmul.Pool.Closure0Closure1Closure0.jumpTargets [24] 23 (cPlt 120 8)
sym_walk hkDrop72 := run ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code
  ProverX64V3Clmul.Pool.Closure0Closure1Closure0.jumpTargets [73] 72 (cPlt 120 8)
sym_walk onWait62 := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets [63] 62
  (cPlt 120 8)
sym_walk onErrno65 := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets [66] 65
  (cPlt 120 8)
sym_walk onWake86 := run ProverX64V3Clmul.Isa.OnceCall.code ProverX64V3Clmul.Isa.OnceCall.jumpTargets [87] 86
  (cGot "syscall" 120 8)
sym_walk tsFail97 := run ThreadStart.code ThreadStart.jumpTargets (98 :: ThreadStart.tOff) 97 (cPlt 88 8)
sym_walk tsLazy90 := run ThreadStart.code ThreadStart.jumpTargets (91 :: ThreadStart.tOff) 90 (cPlt 88 8)
sym_walk shHooks23 := run ProverX64V3Clmul.Pool.Closure0Closure1Shim.code
  ProverX64V3Clmul.Pool.Closure0Closure1Shim.jumpTargets [24] 23 (cPlt 184 8)
sym_walk shLoop26 := run ProverX64V3Clmul.Pool.Closure0Closure1Shim.code
  ProverX64V3Clmul.Pool.Closure0Closure1Shim.jumpTargets [27] 26 (cPlt 184 8)

public section

/-- Each site's walk ends at a `CallLeaf`. -/
theorem callLeaf_sites :
    CallLeaf tsTls14.S0 8 ∧ CallLeaf tsSpec29.S0 8 ∧ CallLeaf tsMem49.S0 8 ∧ CallLeaf tsSelf53.S0 8 ∧
      CallLeaf tsName56.S0 8 ∧ CallLeaf tsFree66.S0 8 ∧ CallLeaf tsSpec93.S0 8 ∧ CallLeaf lzMake8.S0 8 ∧
      CallLeaf lzMake17.S0 8 ∧ CallLeaf lzDel22.S0 8 ∧ CallLeaf lzDel33.S0 8 ∧ CallLeaf hdTls11.S0 8 ∧
      CallLeaf hkTls13.S0 8 ∧ CallLeaf hkDrop23.S0 8 ∧ CallLeaf hkDrop72.S0 8 ∧ CallLeaf onWait62.S0 8 ∧
      CallLeaf onErrno65.S0 8 ∧ CallLeaf onWake86.S0 8 := by
  refine ⟨⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩,
    ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩,
    ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩, ⟨rfl, ?_, rfl⟩⟩ <;>
    exact fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr

/-- `thread_start`'s call of `key::unix::fail` (97) ends at a `CallLeaf`. -/
theorem callLeaf_fail97 : CallLeaf tsFail97.S0 8 :=
  ⟨rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr, rfl⟩

/-- `thread_start`'s call of `LazyKey::lazy_init` (90) ends at a `CallLeaf`. -/
theorem callLeaf_lazy90 : CallLeaf tsLazy90.S0 8 :=
  ⟨rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr, rfl⟩

/-- The shim's call of the spawn hooks (23, the 8 bytes below its frame and the frame) ends at a `CallLeaf`. -/
theorem callLeaf_hooks23 : CallLeaf shHooks23.S0 8 :=
  ⟨rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr, rfl⟩

/-- The shim's call of the pool's loop (26) ends at a `CallLeaf`. -/
theorem callLeaf_loop26 : CallLeaf shLoop26.S0 8 :=
  ⟨rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr, rfl⟩

end

end ProverAsm.Threads.Start
