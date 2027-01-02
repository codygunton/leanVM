import ProverX64V3Clmul.Runtime.Threads.Pool.Site0
import ProverX64V3Clmul.Runtime.Threads.Pool.Run
import ProverAsm.Runtime.OnceOwner

/-!
# Where thread 0 stands at a dispatch site, out of `drain` (threads, step 2)

Thread 0's footprint in the window (`Pool/Site0.lean`) holds at each state of the site's walks, `QuietOpen`'s `J`
from the opening to `drain`'s call and `QuietWait`'s `I` from `drain`'s return to the wait's end. Here is that thread 0
stays in those states along the run: its own steps by the walks' posts (`own_step`: a `step1In` step, read on the
thread's view, ends on its view after the step), the others' moves by the contracts' `others` clauses, given what
the others do to its view (`OthersOpen`, `OthersWait`): that is thread 0's rely `Rq` at `site_feet`.

- `own_step`: a thread whose own state on its view steps within `Rd` and `Wr` (`step1In`, no place of the library)
  stands after its step, on its view, in a state of the step's post, and adds only entries on `Wr`;
- `OpenPos`, `open_next`: thread 0 in `J` on its view, its buffer naming only the opening's stores to `exited` and the
  entry word, `priv` and the return slot (`OpenB`: its other writes, to the generation and to parker words, are
  atomic accesses, which write nothing or drain the buffer), stays so at the next moment, unless it stands at
  `drain`'s entry or at the futex wake;
- `WaitPos`, `wait_next`: thread 0 in `I` on its view, its buffer naming only `E` (what `drain` left in it), stays so
  at the next moment unless it stands at its `out`: its access to the entry word is a locked one, which drains its
  buffer (`direct_empty`), or a `mov` load, which writes nothing (`load_in`); `wait_words`: so it has no entry on the
  pool's words there, `E` apart from them;
- `openPos_foot`, `waitPos_foot`: their footprints (`foot_open`, `foot_wait`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Lift (At IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)

/-- **A step of the sequential proofs is a step of the thread model**: at no place of the library, a `step1In`
step within `Rd` and `Wr` keeps the bytes off `Wr`, the view equal to memory. -/
theorem own_stepAt {tb : BitVec 64} {st : MachineState} {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop}
    (hl : ¬ lib st.pc) (hs : step1In Host.exe Rd Wr st P) :
    Lift.StepAt lib Call Spawn tb (fun q ↦ ¬ Wr q) (fun d₁ d₂ ↦ d₂ = d₁) (fun _ ↦ True) st P :=
  Lift.stepAt_any hl fun d hd ↦ by
    subst hd
    refine stepS.mono ?_ (stepS_of_step1Acc (step1Acc_frame (NativeRustcX64.Sym.step1Acc_iff.mpr hs)))
    rintro st _ ws ⟨⟨hP, hso⟩, hsp'⟩
    exact ⟨⟨hP, rfl, fun q hq ↦ hso q hq, fun sp hs' a ha hF ↦ hF (hsp' sp hs' a (mem_addrs ha).1 (mem_addrs ha).2)⟩,
      changed_of _ fun a _ _ ↦ Site.mem_allAddrs a⟩

include hsys hsp in
/-- **A thread's own step from a state of the sequential proofs**: at no place of the library, its own state on its
view steps within `Rd` and `Wr` (`step1In`) to `P`; its step adds only entries on `Wr` (`QuietAt` off `Wr`), and after
it the thread stands, on its view, in a state of `P`. -/
theorem own_step {i m : Nat} {t : Thr MachineState} {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc)
    (hs : step1In Host.exe Rd Wr (view t.st ((r.s m).view (arch lib Call Spawn) i)) P) (hIS : IS r i m) :
    Lift.QuietAt r i (fun q ↦ ¬ Wr q) m ∧ ∃ l, (r.s (m + 1)).thr i = some { t with st := l } ∧
      P (view l ((r.s (m + 1)).view (arch lib Call Spawn) i)) := by
  have hat : At (fun d₁ d₂ ↦ d₂ = d₁) t ((r.s m).view (arch lib Call Spawn) i)
      (view t.st ((r.s m).view (arch lib Call Spawn) i)) := ⟨rfl, rfl⟩
  obtain ⟨hq, l, m₁, hl', hP, ⟨hv, he⟩, -⟩ := stepAt_run hsys hsp ht hr hat (own_stepAt hl hs) hIS
  refine ⟨hq, l, hl', ?_⟩
  rw [hv, he]
  exact hP

include hsys hsp in
/-- **A thread's own step from a state of the sequential proofs adds at most one group to its buffer**, of entries
on `Wr` only. -/
theorem own_grp {i m : Nat} {t : Thr MachineState} {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc)
    (hs : step1In Host.exe Rd Wr (view t.st ((r.s m).view (arch lib Call Spawn) i)) P) (hIS : IS r i m) :
    (r.s (m + 1)).buf i = (r.s m).buf i ∨
      ∃ es, (r.s (m + 1)).buf i = (r.s m).buf i ++ [es] ∧ ∀ e ∈ es, ∀ y ∈ e.bytes, Wr y.1 := by
  have hat : At (fun d₁ d₂ ↦ d₂ = d₁) t ((r.s m).view (arch lib Call Spawn) i)
      (view t.st ((r.s m).view (arch lib Call Spawn) i)) := ⟨rfl, rfl⟩
  obtain ⟨-, -, -, -, -, hb⟩ := (Lift.can_step_grp hsys hsp ht rfl hr hat (Lg := fun _ ↦ True) trivial
    (own_stepAt hl hs) (fun _ _ h ↦ h) (Lg₂ := fun _ ↦ True) fun h ↦ absurd h hl).2 _ hIS.2 trivial
  exact hb.imp id fun ⟨es, h1, h2⟩ ↦ ⟨es, h1, fun e he y hy ↦ Classical.not_not.1 (h2 e he y hy)⟩

omit [Host] in
/-- **A read's check does not look at `Wr`**: a read of bytes of `Rd` followed by `ok`. -/
theorem allIn_read {Rd Wr Wr' : BitVec 64 → Prop} {P : MachineState → Prop} {A : BitVec 64} {n : UInt64}
    {ok : Unit → Effects} (hok : AllIn Rd Wr P (ok ()) → AllIn Rd Wr' P (ok ()))
    (h : AllIn Rd Wr P (Kraken.require_access Kraken.Effects.require_read_access A n ok)) :
    AllIn Rd Wr' P (Kraken.require_access Kraken.Effects.require_read_access A n ok) := by
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  split <;> split at h <;> simp only [AllIn] at h ⊢ <;>
    first | contradiction | exact ⟨h.1, hok h.2⟩ | exact ⟨h.1, h.2.1, hok h.2.2⟩

open Kraken.X64 (Operation) in
/-- **A `mov` load writes no byte**: a step within `Rd` and `Wr` from the load at `st` is one within `Rd` and no byte. -/
theorem load_in {st : MachineState} {k : Nat} {i : Instr} {sz : Nat}
    (hk : Host.exe.program[k]? = some { directive := .instr i, size := sz }) (hsz : 0 < sz)
    (hpc : Host.exe.addrOf k = st.pc) (hi : IsLoad i) {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop}
    (h : step1In Host.exe Rd Wr st P) : step1In Host.exe Rd (fun _ ↦ False) st P := by
  obtain ⟨m, pc⟩ := st
  rw [Host.exe_getElem?] at hk
  obtain ⟨d, hd, hd'⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨rfl, rfl⟩ := Kraken.Sized.mk.inj hd'
  dsimp only at hpc
  subst hpc
  have hz : ∀ ret : Int64 → MachineData → Effects,
      Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k) ret =
        Directives.interp [{directive := .instr i, size := Host.layout.size k}] m (Host.addrOf k) ret := fun ret ↦
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd hsz) m ret
  replace h : AllIn Rd Wr P (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k)
    (fun pc s => .done ⟨s, pc⟩)) := h
  show AllIn Rd (fun _ ↦ False) P (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m
    (Host.addrOf k) (fun pc s => .done ⟨s, pc⟩))
  rw [hz] at h ⊢
  simp only [Directives.interp, Directive.interp] at h ⊢
  cases i with
  | avx _ _ _ => exact hi.elim
  | regular _ ow op =>
    cases op with
    | mov dst src =>
      cases dst with
      | mem _ => cases src <;> exact hi.elim
      | reg _ =>
        cases src with
        | imm _ => exact hi.elim
        | regOrMem rm =>
          cases rm with
          | reg _ => exact hi.elim
          | mem _ =>
            simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set] at h ⊢
            unfold MachineData.load at h ⊢
            refine allIn_read (fun h' ↦ ?_) h
            revert h'
            generalize Mem.loadInt m.dmem _ ow.bytes = o
            cases o <;> exact id
    | _ => exact hi.elim

omit [Host] in
/-- **An atomic form that is no load is a locked access** (a `lock`-prefixed instruction or an `xchg`). -/
theorem locked_of_form [Host] {i : Instr} {regs : Reg64s} {fs : UInt64} {p : Std.Rco Int64} {a : BitVec 64} {w : Nat}
    (hf : AtomicForm i regs fs p a w) (hn : ¬ IsLoad i) : Locked i regs fs p a w := by
  unfold AtomicForm at hf
  split at hf
  · exact hf
  · exact hf
  · exact absurd trivial hn
  · exact hf.elim

/-! ## From the opening to `drain`'s call -/

/-- **What thread 0 may have in its buffer or write in the opening, at the move `m`** of the window from `a`: the
opening's stores to `exited` and to the entry word, and what it may write (`OpenWr`) at a move of the window up to
`m`, at its view there. -/
def OpenW [Kraken.Labels] (r : Run (arch lib Call Spawn)) (T : Nat) (wp : BitVec 64) (priv : BitVec 64 → Prop)
    (mc : MachineData) (a m : Nat) (q : BitVec 64) : Prop :=
  InRange (reg mc .rdi + BitVec.ofNat 64 poolExited) 8 q ∨ InRange (reg mc .rdi + BitVec.ofNat 64 poolEntry) 8 q ∨
    ∃ m', a ≤ m' ∧ m' ≤ m ∧ OpenWr T wp priv mc ((r.s m').view (arch lib Call Spawn) 0) q

theorem OpenW.mono [Kraken.Labels] {T : Nat} {wp : BitVec 64} {priv : BitVec 64 → Prop} {mc : MachineData}
    {a m m' : Nat} (hm : m ≤ m') {q : BitVec 64} (h : OpenW r T wp priv mc a m q) : OpenW r T wp priv mc a m' q :=
  h.imp id (Or.imp id fun ⟨k, h1, h2, h3⟩ ↦ ⟨k, h1, Nat.le_trans h2 hm, h3⟩)

/-- **What thread 0's buffer may name in the opening**: the opening's stores to `exited` and to the entry word,
`priv` and the return slot of `drain`'s call. Its other writes there, to the generation and to the parker words of
started workers, are atomic accesses (`QuietOpen.quiet`): a load writes nothing (`load_in`), a locked access drains
the buffer (`direct_empty`). So the buffer names no byte of the generation (`site_feet`'s `hb0g`). -/
def OpenB (priv : BitVec 64 → Prop) (mc : MachineData) (q : BitVec 64) : Prop :=
  InRange (reg mc .rdi + BitVec.ofNat 64 poolExited) 8 q ∨ InRange (reg mc .rdi + BitVec.ofNat 64 poolEntry) 8 q ∨
    priv q ∨ InRange (rspOf mc) 8 q

/-- What the buffer may name in the opening is among what thread 0 may write there up to `m`. -/
theorem OpenB.openW [Kraken.Labels] {T : Nat} {wp : BitVec 64} {priv : BitVec 64 → Prop} {mc : MachineData}
    {a m : Nat} (ham : a ≤ m) {q : BitVec 64} (h : OpenB priv mc q) : OpenW r T wp priv mc a m q :=
  h.imp_right (Or.imp_right fun h ↦ ⟨m, ham, Nat.le_refl m, h.elim .inl fun h ↦ .inr (.inl h)⟩)

omit [Host] in
/-- **The buffer in the opening names no byte of the generation** (the pool's word at offset `0`), `priv` and the
return slot apart from it: the opening's stores are to `exited` and the entry word. -/
theorem openB_gen {priv : BitVec 64 → Prop} {mc : MachineData}
    (hWg : ∀ q, priv q ∨ InRange (rspOf mc) 8 q → ¬ InRange (reg mc .rdi) 8 q) {q : BitVec 64}
    (h : OpenB priv mc q) : ¬ InRange (reg mc .rdi) 8 q := by
  rcases h with h | h | h | h
  · unfold InRange poolExited at *; intro h'; bv_omega
  · unfold InRange poolEntry at *; intro h'; bv_omega
  · exact hWg q (.inl h)
  · exact hWg q (.inr h)

/-- **Thread 0 in the opening at `m`**: running, its own state on its view in `J`, its buffer naming only `OpenB`. -/
def OpenPos (r : Run (arch lib Call Spawn)) (priv : BitVec 64 → Prop) (mc : MachineData) (J : MachineState → Prop)
    (m : Nat) : Prop :=
  ∃ t, (r.s m).thr 0 = some t ∧ t.mode = .run ∧ J (view t.st ((r.s m).view (arch lib Call Spawn) 0)) ∧
    BufIn r 0 m (OpenB priv mc)

include hsys hsp in
/-- **Thread 0 stays in the opening**: in `OpenPos` at a move `m`, neither at `drain`'s entry nor at a place of the
library (the futex wake), it is in `OpenPos` at `m + 1` when, if the move is not its step, the others keep its view
as `OthersOpen` says (its rely). Its own step is one of the walk's (`QuietOpen.quiet`): a plain write to `priv` or
the return slot, or an atomic access, a load writing nothing or a locked access draining the buffer. -/
theorem open_next {rt : Runtime} {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop}
    {o : MachineState} {mc : MachineData} {J : MachineState → Prop} {μ : MachineState → Nat}
    (hQ : QuietOpen Host.exe rt S T wp σ slot priv o mc J μ) {m : Nat}
    (h : OpenPos r priv mc J m)
    (hpc : ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ Kraken.label! drainLabel ∧ ¬ lib t.st.pc)
    (hR : ¬ IS r 0 m → OthersOpen T (reg mc .rdi) wp σ.thr (rspOf mc) (fun q ↦ slot q ∨ priv q ∨
      scratchRet mc (S + drainFrame) q ∨ InRange (reg mc .rdi) 8 q ∨
        InRange (reg mc .rdi + BitVec.ofNat 64 poolWorkers) 16 q ∨ ¬ GotApart q 1)
      ((r.s m).view (arch lib Call Spawn) 0) ((r.s (m + 1)).view (arch lib Call Spawn) 0)) :
    OpenPos r priv mc J (m + 1) := by
  obtain ⟨t, ht, hr, hJ, hb⟩ := h
  by_cases hIS : IS r 0 m
  · obtain ⟨hd, hl⟩ := hpc t ht
    -- a step writing only `priv` and the return slot adds only entries on them
    have hstep : ∀ {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop},
        step1In Host.exe Rd Wr (view t.st ((r.s m).view (arch lib Call Spawn) 0)) P → (∀ s, P s → J s) →
        (∀ q, Wr q → priv q ∨ InRange (rspOf mc) 8 q) → OpenPos r priv mc J (m + 1) := fun hs hPJ hWr ↦ by
      obtain ⟨hq, l, hl', hP⟩ := own_step hsys hsp ht hr hl hs hIS
      refine ⟨_, hl', hr, hPJ _ hP, bufIn_next hb fun _ e he ↦ (hq.2 e he).imp id fun h y hy ↦ ?_⟩
      exact .inr (.inr (hWr _ (Classical.byContradiction (h y hy))))
    rcases hQ.quiet _ hJ with ⟨hpc', -⟩ | ⟨a', -, hs⟩ | ⟨a', -, ⟨k, i, sz, hk, hsz, hpc', a'', -, hf⟩, hs⟩ |
      ⟨_, -, -, -, hpc', -⟩
    · exact absurd hpc' hd
    · exact hstep hs (fun _ h ↦ h.1) fun _ h ↦ h
    · -- an atomic access: a load writes nothing, a locked access drains the buffer
      by_cases hld : IsLoad i
      · exact hstep (load_in hk hsz hpc' hld hs) (fun _ h ↦ h.1) fun _ h ↦ h.elim
      obtain ⟨-, l, hl', hP⟩ := own_step hsys hsp ht hr hl hs hIS
      have hfl : FlushAt Host.exe t.st := ⟨k, i, sz, hk, hsz, hpc', .inl ⟨a''.1, a''.2, locked_of_form hf hld⟩⟩
      have he : (r.s (m + 1)).buf 0 = [] :=
        direct_empty (Call := Call) hsp ht hr hl (fun h ↦ hl (h ▸ hsys)) hfl hIS.2
      exact ⟨_, hl', hr, hP.1, fun e he' ↦ by simp [he] at he'⟩
    · exact absurd (hpc' ▸ hsys) hl
  · have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
    exact ⟨t, ht', hr, (hQ.others (view t.st ((r.s m).view (arch lib Call Spawn) 0)) _ hJ (hR hIS)).1,
      bufIn_next hb fun h ↦ absurd h hIS⟩

include hsys hsp in
/-- **Thread 0 in the opening is within its footprint**: in `OpenPos` at `m`, at no place of the library and not at
`drain`'s entry, it reads only `OpenRd` and writes only `OpenW` at `m`. -/
theorem openPos_foot {rt : Runtime} {S T : Nat} {wp : BitVec 64} {σ : RtState} {slot priv : BitVec 64 → Prop}
    {o : MachineState} {mc : MachineData} {J : MachineState → Prop} {μ : MachineState → Nat}
    (hQ : QuietOpen Host.exe rt S T wp σ slot priv o mc J μ) {a m : Nat} (ham : a ≤ m)
    (h : OpenPos r priv mc J m)
    (hpc : ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ Kraken.label! drainLabel ∧ ¬ lib t.st.pc) :
    FootAt r 0 m (OpenW r T wp priv mc a m)
      (OpenRd T wp slot priv mc ((r.s m).view (arch lib Call Spawn) 0)) := by
  obtain ⟨t, ht, hr, hJ, hb⟩ := h
  exact foot_open hsys hsp hQ ht hr (hpc t ht).2 (hpc t ht).1 hJ hb (fun _ h ↦ h.openW ham)
    fun q hq ↦ .inr (.inr ⟨m, ham, Nat.le_refl m, hq⟩)

/-! ## From `drain`'s return to the wait's end -/

/-- **Thread 0 in its wait at `m`**: running, its own state on its view in `I`, its buffer naming only `E` (what
`drain` left in it). -/
def WaitPos (r : Run (arch lib Call Spawn)) (I : MachineState → Prop) (E : BitVec 64 → Prop) (m : Nat) : Prop :=
  ∃ t, (r.s m).thr 0 = some t ∧ t.mode = .run ∧ I (view t.st ((r.s m).view (arch lib Call Spawn) 0)) ∧
    BufIn r 0 m E

/-- **A buffer naming only bytes apart from the pool's words has no entry on them.** -/
theorem wordEnts_nil {j m : Nat} {E : BitVec 64 → Prop} (hb : BufIn r j m E) {p : BitVec 64}
    (hE : ∀ q, E q → ¬ WordByte p q) : wordEnts p ((r.s m).buf j) = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun e he ↦ ?_
  obtain ⟨hmem, hw⟩ := List.mem_filter.1 he
  obtain ⟨x, hx, hxq⟩ : OnWords p e := by simpa using hw
  exact hE _ (hb e hmem x hx) hxq

/-- **In its wait thread 0 has no entry on the pool's words** (`others_wait`'s `hw0`), `E` apart from them. -/
theorem wait_words {I : MachineState → Prop} {E : BitVec 64 → Prop} {m : Nat} (h : WaitPos r I E m)
    {p : BitVec 64} (hE : ∀ q, E q → ¬ WordByte p q) : wordEnts p ((r.s m).buf 0) = [] :=
  let ⟨_, _, _, _, hb⟩ := h
  wordEnts_nil hb hE

include hsys hsp in
/-- **Thread 0 stays in its wait**: in `WaitPos` at `m`, not at its `out` and at no place of the library, it is in
`WaitPos` at `m + 1` when, if the move is not its step, the others keep its view as `OthersWait` says (its rely). -/
theorem wait_next {p : BitVec 64} {slot : BitVec 64 → Prop} {mc : MachineData} {J : MachineState → Prop}
    {out : Int64} {I : MachineState → Prop} (hQ : QuietWait Host.exe p slot mc J out I) {E : BitVec 64 → Prop}
    {m : Nat} (h : WaitPos r I E m)
    (hpc : ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out ∧ ¬ lib t.st.pc)
    (hR : ¬ IS r 0 m → OthersWait p slot ((r.s m).view (arch lib Call Spawn) 0)
      ((r.s (m + 1)).view (arch lib Call Spawn) 0)) :
    WaitPos r I E (m + 1) := by
  obtain ⟨t, ht, hr, hI, hb⟩ := h
  by_cases hIS : IS r 0 m
  · obtain ⟨hout, hl⟩ := hpc t ht
    have hstep : ∀ {Rd : BitVec 64 → Prop} {P : MachineState → Prop},
        step1In Host.exe Rd (fun _ ↦ False) (view t.st ((r.s m).view (arch lib Call Spawn) 0)) P →
        (∀ s, P s → I s) → WaitPos r I E (m + 1) := fun hs hPI ↦ by
      obtain ⟨hq, l, hl', hP⟩ := own_step hsys hsp ht hr hl hs hIS
      exact ⟨_, hl', hr, hPI _ hP, bufIn_next hb fun _ e he ↦ (hq.2 e he).imp id fun h y hy ↦
        (Classical.byContradiction (h y hy)).elim⟩
    rcases hQ.quiet _ hI with ⟨hpc', -⟩ | hs | ⟨⟨k, i, sz, hk, hsz, hpc', a, -, hf⟩, hs⟩
    · exact absurd hpc' hout
    · exact hstep hs fun _ h ↦ h
    · by_cases hld : IsLoad i
      · exact hstep (load_in hk hsz hpc' hld hs) fun _ h ↦ h.1
      · obtain ⟨-, l, hl', hP⟩ := own_step hsys hsp ht hr hl hs hIS
        have hfl : FlushAt Host.exe t.st := ⟨k, i, sz, hk, hsz, hpc', .inl ⟨a.1, a.2, locked_of_form hf hld⟩⟩
        have he : (r.s (m + 1)).buf 0 = [] :=
          direct_empty (Call := Call) hsp ht hr hl (fun h ↦ hl (h ▸ hsys)) hfl hIS.2
        exact ⟨_, hl', hr, hP.1, fun e he' ↦ by simp [he] at he'⟩
  · have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
    exact ⟨t, ht', hr, hQ.others (view t.st ((r.s m).view (arch lib Call Spawn) 0)) _ hI (hR hIS),
      bufIn_next hb fun h ↦ absurd h hIS⟩

include hsys hsp in
/-- **Thread 0 in its wait is within its footprint**: in `WaitPos` at `m`, not at its `out` and at no place of the
library, it reads only its slots and the pool's counts and writes only `E` and the entry word. -/
theorem waitPos_foot {p : BitVec 64} {slot : BitVec 64 → Prop} {mc : MachineData} {J : MachineState → Prop}
    {out : Int64} {I : MachineState → Prop} (hQ : QuietWait Host.exe p slot mc J out I) {E : BitVec 64 → Prop}
    {m : Nat} (h : WaitPos r I E m)
    (hpc : ∀ t, (r.s m).thr 0 = some t → t.st.pc ≠ out ∧ ¬ lib t.st.pc) :
    FootAt r 0 m (fun q ↦ E q ∨ InRange (p + BitVec.ofNat 64 poolEntry) 8 q) (fun q ↦ slot q ∨ Counts p q) := by
  obtain ⟨t, ht, hr, hI, hb⟩ := h
  exact foot_wait hsys hsp hQ ht hr (hpc t ht).2 (hpc t ht).1 hI hb (fun _ h ↦ .inl h) fun _ h ↦ .inr h

end

end ProverAsm.Threads.Pool
