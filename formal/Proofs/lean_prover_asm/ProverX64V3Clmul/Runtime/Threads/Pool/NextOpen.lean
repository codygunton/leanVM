import ProverX64V3Clmul.Runtime.Threads.Pool.DispLate

/-!
# The next opening's certificate on thread 0's real view (`repl_next_opening`)

After one dispatch's end (`DrainEnds`) thread 0 runs its sequential code to the next site's opening, and
`between_jobs` (BetweenJobs' statement, `drafts/live/BETWEEN-STATEMENT.lean`) puts it there in the real run. Thread 0
stands where the sequential opening `o` stands, and its real view `d₀` agrees with `o`'s memory on its own bytes
`Mine L H`, holding the blocks `H`. The next site's sequential proof gives `DispatchAt` at `o`. `repl_next_opening`
gives it at thread 0's real state `view t.st d₀` (`DispatchAt.late_idle`).

The rest of `d₀` is whatever the idle pool and the library left, and the facts on it that the certificate needs are
`IdleView`'s fields. They are internal premises of the pool line, named each, none of them a row's:

- `rtAt`, `live`, `threads`, `own`, `kept`, `hole`: the runtime's state `σ'` at `d₀` (LibraryView; the ruling of
  1 Jan: one clause of `LibModel`, `RtViews`, drafted in `drafts/live/RTVIEWS-DRAFT.md`, not yet in Design);
- `rseq`: thread 0's `rseq` area (`Rseq` at `L.tp 0`, which the kernel writes at any moment) is the runtime's or
  unmapped at `o` (LibraryView: Design's `LibCalls.own` holds each thread's `rseq` area);
- `idle`: each byte an idle pool touches, or static it writes, is one it may write late (`LateFree`), the runtime's,
  or the generation or `Pool::entry` (the layout; the ruling of 1 Jan: an obligation of the end theorem on `L`,
  proved with `L` fixed by the setup's real layout);
- `woken`, `ids`: the workers' array changed only as `Woken` allows and each started worker holds its number
  (`Start.once_mem`);
- `cover`: every byte of `o`'s memory that is mapped, not the runtime's, neither an idle byte nor a static, and not
  in thread 0's `rseq` area is thread 0's (`Mine L H`, which leaves the `rseq` area out by its definition; layout:
  thread 0's stack, thread-locals, `errno`, the image and its blocks are all that is left, the other threads' bytes
  being idle or the runtime's);
- `keep`: the bytes the site's opening keeps (`OpenKeep`) and the word above its return address are thread 0's or
  the generation. It has no `rseq` gap: no instruction of the program reads the `rseq` area, so no site keeps a byte
  of it, and `Mine`'s exemption is what `keep` needs. Nor have `gen` and `entry`: both words lie in the `Pool`, a
  heap block, off every thread's `rseq` area;
- `gen`, `entry`: the generation and `Pool::entry` are as at `o` (thread 0 is their only writer between two
  dispatches: a worker reads the generation, and a closed entry word is only read).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads.X64

/-- **What the next opening needs of thread 0's real view `d₀`**, beside `between_jobs`' agreement on `Mine L H`:
the opening `o` and the call `m` of the next site's sequential proof, the runtime at `σ` there and at `σ'` at `d₀`
(internal premises of the pool line; see the module's docstring for each field's owner). -/
structure IdleView [Host] (rt : Runtime) (S T : Nat) (wp : BitVec 64) (tbs : Nat → BitVec 64)
    (slot priv : BitVec 64 → Prop) (L : PoolLayout) (H : List (BitVec 64 × Nat)) (σ σ' : RtState)
    (o : MachineState) (m : MachineData) (d₀ : DataMem) : Prop where
  rtAt : RtAt rt σ' d₀
  live : σ'.live = σ.live
  threads : SameThreads σ σ'
  own : ∀ q, σ'.own q → σ.own q ∨ (o.data.dmem.get? q).isNone
  kept : KeptOff σ.own o.data.dmem d₀
  hole : ∀ q, InHole q → (o.data.dmem.get? q).isNone → (d₀.get? q).isNone
  rseq : ∀ q, Rseq (L.tp 0) q → σ.own q ∨ (o.data.dmem.get? q).isNone
  idle : ∀ q, IdleBytes L q ∨ L.statics q →
    LateFree σ wp T tbs q ∨ σ.own q ∨ InRange (reg m .rdi) 8 q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q
  woken : Woken T wp σ.thr o.data.dmem d₀
  ids : WorkerIdsSet T wp tbs o.data.dmem → WorkerIdsSet T wp tbs d₀
  cover : ∀ q, ¬ (IdleBytes L q ∨ L.statics q ∨ σ.own q ∨ (o.data.dmem.get? q).isNone) → ¬ Rseq (L.tp 0) q →
    X64.Mine L H q
  keep : ∀ q, OpenKeep S slot priv m q ∨ InRange (rspOf m + 8#64) 8 q → X64.Mine L H q ∨ InRange (reg m .rdi) 8 q
  gen : ∀ q, InRange (reg m .rdi) 8 q → d₀.get? q = o.data.dmem.get? q
  entry : ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q → d₀.get? q = o.data.dmem.get? q

/-- **Some thread stands at a stop between `n` and `k`** (at `j` with `n ≤ j < k`): a stop entry or an end of the
process of `DrainEnds` (`EndStop lib`, the one stop set, or `PanicStop lib`: the safety clause's set). Where `Ends`'
keep window after the end at `n` stops (`Design/Run.lean`), so `between_jobs` ends at the next opening or here. The end
theorem splits it: its `EndStop` part is an end of the process, as in `Ends`; its `PanicStop` part is excluded by the
no-panic obligations of the jobs and of the plain code between two dispatches. -/
def StopBefore [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    (r : Run (arch lib Call Spawn)) (n k : Nat) : Prop :=
  ∃ j, n ≤ j ∧ j < k ∧
    ¬ NoStop (fun st ↦ EndStop lib st ∨ PanicStop lib st) (r.s j)

end ProverAsm.Threads.Pool

namespace ProverAsm.Runtime.DispatchAt

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.Pool ProverAsm.Threads.X64

/-- **The next site's certificate at thread 0's real opening** (`between_jobs` → the next `ReplOpen`): from
`DispatchAt` at the sequential opening `o` and call `m` with the runtime at `σ`, thread 0 standing where `o` stands
(`hat`) with its real view `d₀` agreeing with `o`'s memory on its bytes `Mine L H` (`hag`: `between_jobs`' end), and
`IdleView` of `d₀`: `DispatchAt` at thread 0's real state, with the runtime at `σ'` (the same live blocks) and the
call's view `lateView`, a `Late` change of `m`. It holds at any site; the pool line takes it at `replicate`'s. -/
theorem repl_next_opening [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job}
    {cell : BitVec 64} {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat} {wp : BitVec 64} {o : MachineState}
    {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J I stop : MachineState → Prop}
    (h : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop)
    {L : PoolLayout} {H : List (BitVec 64 × Nat)} {t : Thr MachineState} {d₀ : DataMem}
    (hat : view t.st d₀ = view o d₀) (hag : ∀ q, X64.Mine L H q → d₀.get? q = o.data.dmem.get? q)
    (V : IdleView rt S T wp tbs slot priv L H σ σ' o m d₀) :
    σ'.live = σ.live ∧ Late rt T wp tbs σ m.dmem σ' (lateView S T wp priv o m d₀) ∧
      DispatchAt rt S T tbs off job cell σ' lines wp (view t.st d₀)
        { m with dmem := lateView S T wp priv o m d₀ } slot priv out J I stop := by
  have hsame : SameOutside o.data.dmem d₀ fun q ↦
      IdleBytes L q ∨ L.statics q ∨ σ.own q ∨ (o.data.dmem.get? q).isNone :=
    fun q hq ↦ hag q (V.cover q hq fun hr ↦ hq ((V.rseq q hr).elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦
      .inr (.inr (.inr h))))
  have hK : ∀ q, OpenKeep S slot priv m q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 q ∨
      InRange (rspOf m + 8#64) 8 q → d₀.get? q = o.data.dmem.get? q := by
    rintro q (hq | hq | hq)
    · exact (V.keep q (.inl hq)).elim (hag q) (V.gen q)
    · exact V.entry q hq
    · exact (V.keep q (.inr hq)).elim (hag q) (V.gen q)
  rw [hat]
  exact h.late_idle V.rtAt V.live V.threads V.own V.kept V.hole hsame V.idle V.woken V.ids hK

/-- **The next site's certificate, or a stop before it**: `between_jobs` ends with thread 0 at the next opening, its
view agreeing on `Mine L H` and `IdleView` holding, or with some thread standing at a stop since the end at `n`
(`StopBefore`: the keep window of `Ends` stops there, and after it nothing is said of any thread). So does this: no
run with a late stop, a refused thread-local key among them, is lost. -/
theorem repl_next_opening_or [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
    {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
    {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job}
    {cell : BitVec 64} {σ σ' : RtState} {lines : Nat → BitVec 64 × Nat} {wp : BitVec 64} {o : MachineState}
    {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J I stop : MachineState → Prop}
    (h : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J I stop)
    {L : PoolLayout} {H : List (BitVec 64 × Nat)} {t : Thr MachineState} {d₀ : DataMem}
    {r : Run (arch lib Call Spawn)} {n k : Nat}
    (hor : StopBefore r n k ∨ (view t.st d₀ = view o d₀ ∧ (∀ q, X64.Mine L H q → d₀.get? q = o.data.dmem.get? q) ∧
      IdleView rt S T wp tbs slot priv L H σ σ' o m d₀)) :
    StopBefore r n k ∨ (σ'.live = σ.live ∧ Late rt T wp tbs σ m.dmem σ' (lateView S T wp priv o m d₀) ∧
      DispatchAt rt S T tbs off job cell σ' lines wp (view t.st d₀)
        { m with dmem := lateView S T wp priv o m d₀ } slot priv out J I stop) :=
  hor.imp id fun ⟨hat, hag, V⟩ ↦ repl_next_opening h hat hag V

end ProverAsm.Runtime.DispatchAt
