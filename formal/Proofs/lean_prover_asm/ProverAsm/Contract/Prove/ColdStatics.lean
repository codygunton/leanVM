module

public import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Heavy

/-!
# The state of a setup's call: the pool not set up

A dispatch reads `TOPOLOGY`, and with two threads or more `POOL`. Where one is not set up, the code calls its setup
(`TopologyInitSpec`, `PoolInitSpec`). Here is the state at such a call.

- `ColdAt`: the process with no pool, in the memory of `m` with the runtime at `σ`. It is `LeftReady` with `PoolCold`,
  without the values that the setups do not read. In particular `IN_TASK` is not `0`: a dispatch sets it to `1` before
  it tests `TOPOLOGY`.
- `ImageLink`: the addresses of the linked file and of the dispatcher's thread-locals. `CallImage` gives it.
- `SetupStack`: the call's stack is off the runtime, the image, the thread-locals and the scratch's line.
- `ColdAt.of_loaded`: the first call of the process is in this state.
- `Obj`: a static of the image or a thread-local of the dispatcher. Two different ones are apart (`obj_apart`), so a
  list of different ones meets `StaticsReady` (`staticsReady_of`).

`setup_sub_prove`: Prove's image lists all that the setups read.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The objects of an image and the dispatcher's thread-locals**, by address. -/
def imageRegions (I : Image) (tb : BitVec 64) : List (BitVec 64 × Nat) := (I.fixed ++ I.writable) ++ I.cells tb

/-- **The process with no pool**, in the memory of `m` with the runtime at `σ`, the dispatcher's block of thread-local
storage at `tb` and the line `line` in its `SCRATCH`:

- `run`, `file`, `loader`, `image`, `hole`: as in `LeftReady`;
- `once`, `std`, `worker`, `threads`, `scratch`: `POOL` is not set up, std's statics are usable, the dispatcher's number
  is `0`, no worker exists, and `SCRATCH` holds `line`;
- `panic`, `random`: no thread panics, and the statics of `hashmap_random_keys` are usable. -/
structure ColdAt (I : Image) (rt : Runtime) (σ : RtState) (tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat)
    (m : MachineData) : Prop where
  run : RtAt rt σ m.dmem
  once : PoolUninit m.dmem
  std : StdUsable tb m.dmem
  worker : ProverAsm.Runtime.WordAt m.dmem (tb + addrOf workerIdDtpoffLabel) 8 0
  threads : ∀ i, 0 < i → σ.tls i = 0
  scratch : TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ line) m.dmem
  panic : NoPanic m.dmem
  random : RandomStatics m.dmem
  file : FileAt I m.dmem
  loader : LoaderAt I off m
  image : ∀ r ∈ imageRegions I tb, Mapped m.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  hole : HoleUnmapped m.dmem

/-- **The addresses**: the linked file's (`LinkOk`), and the dispatcher's thread-locals: none wraps around or holds a
byte of a GOT slot, none is in an object of the image, and two are apart. `path`: std's error for a path with a NUL
byte is not at the address `0`, which the code reads as success. -/
structure ImageLink (I : Image) (tb : BitVec 64) : Prop where
  link : LinkOk I
  cellsNoWrap : ∀ r ∈ I.cells tb, NoWrap r.1 r.2
  cellsGot : ∀ r ∈ I.cells tb, GotApart r.1 r.2
  cellsOff : ∀ r ∈ I.fixed ++ I.writable, ∀ c ∈ I.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q
  cellsApart : ∀ a ∈ I.locals, ∀ b ∈ I.locals, a ≠ b →
    ∀ q, InRange (tb + addrOf a.1) a.2 q → ¬ InRange (tb + addrOf b.1) b.2 q
  path : addrOf hrkPathError ≠ 0

/-- **The stack of a setup's call** at its entry `m`: `S` bytes and the return address, off the runtime's memory, the
image, the thread-locals, the scratch's line and the runtime's GOT slots; the direction flag clear and RSP `8` modulo
`16`. -/
structure SetupStack (I : Image) (S : Nat) (σ : RtState) (tb : BitVec 64) (line : BitVec 64 × Nat) (m : MachineData) :
    Prop where
  stack : StackOk m S
  off : ∀ q, scratchRet m S q → ¬ σ.own q ∧ ¬ InRegions (imageRegions I tb) q ∧
    ¬ InRange (lineBlock line).1 (lineBlock line).2 q
  got : GotOffStack m S
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8

end

/-! ## Statics and thread-locals -/

/-- A static of the image (`static`) or a thread-local of the dispatcher (`cell`), with its size. -/
inductive Obj where
  | static (l : Label × Nat)
  | cell (l : Label × Nat)
deriving DecidableEq

/-- The object is listed in the image. -/
def Obj.In (I : Image) : Obj → Prop
  | .static l => l ∈ I.statics
  | .cell l => l ∈ I.locals

instance (I : Image) : (o : Obj) → Decidable (o.In I)
  | .static l => inferInstanceAs (Decidable (l ∈ I.statics))
  | .cell l => inferInstanceAs (Decidable (l ∈ I.locals))

/-- Its size. -/
def Obj.size : Obj → Nat
  | .static l => l.2
  | .cell l => l.2

/-- Its bytes, the dispatcher's block at `tb`. -/
def Obj.at [Kraken.Labels] (tb : BitVec 64) : Obj → BitVec 64 × Nat
  | .static l => (addrOf l.1, l.2)
  | .cell l => (tb + addrOf l.1, l.2)

/-- What `TOPOLOGY`'s setup writes beside `TOPOLOGY` (`topoStatics`). -/
def topoObjs : List Obj := [.static (envLockLabel, 12), .static (statxStateLabel, 1), .cell (keysDtpoffLabel, 24),
  .static (hrkOsFunctions, 8), .static (hrkDevice, 8), .static (hrkAvail, 1), .static (hrkInsecure, 1)]

/-- What it keeps of std's statics (`topoKeptStatics`). -/
def topoKeptObjs : List Obj :=
  [.static (spawnMinLabel, 8), .static (minStackDlsymLabel, 8), .cell (spawnHooksDtpoffLabel, 16)]

/-- What `POOL`'s setup writes beside `POOL` (`spawnStatics`). -/
def spawnObjs : List Obj := [.static (spawnMinLabel, 8), .static (minStackDlsymLabel, 8), .static (envLockLabel, 12),
  .cell (spawnHooksDtpoffLabel, 16)] ++ startStatics.map .static

/-- What `hashmap_random_keys` writes (`hrkWrites`). -/
def hrkObjs : List Obj :=
  [.static (hrkDevice, 8), .static (hrkAvail, 1), .static (hrkInsecure, 1), .static (hrkOsFunctions, 8)]

/-- The statics that a dispatch reads. -/
def dispatchObjs : List Obj :=
  [.static (topologyLabel, 24), .static (poolLabel, 16), .static (globalPanicCountLabel, 8)]

/-- The dispatcher's thread-locals that a setup keeps. -/
def threadObjs : List Obj :=
  [.cell (scratchDtpoffLabel, scratchCellBytes), .cell (workerIdDtpoffLabel, 8), .cell (inTaskDtpoffLabel, 1)]

/-- All of them. -/
def setupObjs : List Obj := topoObjs ++ topoKeptObjs ++ spawnObjs ++ hrkObjs ++ dispatchObjs ++ threadObjs

end

public section

/-! ## The lists -/

/-- **Prove's image lists all that the setups read.** -/
theorem setup_sub_prove : setupImage.Sub proveImage where
  tables _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  parts _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  reads _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  aligns _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  slots _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  jumps _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  got _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  weak _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  tls _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  statics _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  onces _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  locals _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  groups _ h := List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem setupObjs_static : ∀ o ∈ setupObjs, o.In setupImage := by decide +kernel

theorem setupObjs_pos : ∀ o ∈ setupObjs, 0 < o.size := by decide +kernel

/-- The objects of the setups are in each image that lists what the setups read. -/
theorem setupObj_in {I : Image} (hI : setupImage.Sub I) {o : Obj} (ho : o ∈ setupObjs) : o.In I := by
  have h := setupObjs_static o ho
  cases o with
  | static l => exact hI.statics h
  | cell l => exact hI.locals h

section
variable [Kraken.Labels] {I : Image} {rt : Runtime} {σ : RtState} {tb : BitVec 64} {off S : Nat}
  {line : BitVec 64 × Nat} {m : MachineData}

/-! ## The bytes of the image -/

theorem Obj.region {o : Obj} (h : o.In I) : o.at tb ∈ imageRegions I tb := by
  cases o with
  | static l => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, h, rfl⟩))
  | cell l => exact List.mem_append_right _ (List.mem_map.mpr ⟨l, h, rfl⟩)

theorem fixed_region {r : BitVec 64 × Nat} (h : r ∈ I.fixed) : r ∈ imageRegions I tb :=
  List.mem_append_left _ (List.mem_append_left _ h)

/-- **A byte of the image or of a thread-local at a setup's call**: data memory, not the runtime's, not on the stack. -/
theorem ColdAt.byte (h : ColdAt I rt σ tb off line m) (hs : SetupStack I S σ tb line m) {r : BitVec 64 × Nat}
    (hr : r ∈ imageRegions I tb) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m S q :=
  ⟨BarFix.mapped (h.image r hr).1 hq, ((h.image r hr).2 q hq).1, fun hx => (hs.off q hx).2.1 ⟨r, hr, hq⟩⟩

theorem ImageLink.noWrap (h : ImageLink I tb) {r : BitVec 64 × Nat} (hr : r ∈ imageRegions I tb) : NoWrap r.1 r.2 :=
  (List.mem_append.mp hr).elim (h.link.noWrap r) (h.cellsNoWrap r)

theorem ImageLink.got (h : ImageLink I tb) {r : BitVec 64 × Nat} (hr : r ∈ imageRegions I tb) : GotApart r.1 r.2 :=
  (List.mem_append.mp hr).elim (h.link.got r) (h.cellsGot r)

/-- **Two different objects share no byte.** -/
theorem obj_disjoint (h : ImageLink I tb) {a b : Obj} (ha : a.In I) (hb : b.In I) (hne : a ≠ b) {q : BitVec 64}
    (hq : InRange (a.at tb).1 (a.at tb).2 q) : ¬ InRange (b.at tb).1 (b.at tb).2 q := fun hq' => by
  have ra := h.noWrap (Obj.region (tb := tb) ha)
  have rb := h.noWrap (Obj.region (tb := tb) hb)
  cases a with
  | static a =>
    cases b with
    | static b => exact Fragment.not_apart ra rb hq hq' (h.link.apart a ha b hb fun e => hne (congrArg _ e))
    | cell b =>
      exact h.cellsOff _ (List.mem_append_right _ (List.mem_map.mpr ⟨a, ha, rfl⟩)) _
        (List.mem_map.mpr ⟨b, hb, rfl⟩) q hq hq'
  | cell a =>
    cases b with
    | static b =>
      exact h.cellsOff _ (List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩)) _
        (List.mem_map.mpr ⟨a, ha, rfl⟩) q hq' hq
    | cell b => exact h.cellsApart a ha b hb (fun e => hne (congrArg _ e)) q hq hq'

/-- **An object shares no byte with what the program only reads.** -/
theorem obj_fixed (h : ImageLink I tb) {o : Obj} (ho : o.In I) {r : BitVec 64 × Nat} (hr : r ∈ I.fixed) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : ¬ InRange (o.at tb).1 (o.at tb).2 q := by
  cases o with
  | static l => exact h.link.off r hr _ (List.mem_map.mpr ⟨l, ho, rfl⟩) q hq
  | cell l => exact h.cellsOff r (List.mem_append_left _ hr) _ (List.mem_map.mpr ⟨l, ho, rfl⟩) q hq

/-- **Two different objects are apart.** -/
theorem obj_apart (h : ImageLink I tb) {a b : Obj} (ha : a.In I) (hb : b.In I) (hne : a ≠ b)
    (h0 : 0 < (a.at tb).2) (h1 : 0 < (b.at tb).2) : Apart (a.at tb).1 (a.at tb).2 (b.at tb).1 (b.at tb).2 :=
  Fragment.apart_of_disjoint h0 h1 (h.noWrap (Obj.region ha)) (h.noWrap (Obj.region hb)) fun _ hq =>
    obj_disjoint h ha hb hne hq

theorem Obj.size_at (o : Obj) : (o.at tb).2 = o.size := by cases o <;> rfl

/-- Different objects of the setups are pairwise apart. -/
theorem objs_pairwise (h : ImageLink I tb) (hI : setupImage.Sub I) {os : List Obj} (ho : os ⊆ setupObjs)
    (hd : os.Nodup) : (os.map (·.at tb)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hd
  exact obj_apart h (setupObj_in hI (ho ha)) (setupObj_in hI (ho hb)) hab (by
    rw [Obj.size_at]
    exact setupObjs_pos a (ho ha)) (by
    rw [Obj.size_at]
    exact setupObjs_pos b (ho hb))

/-- **`StaticsReady`** for different objects of the setups, off the bytes `R`. -/
theorem staticsReady_of (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    (hI : setupImage.Sub I) {os : List Obj} (ho : os ⊆ setupObjs) (hd : os.Nodup) {R : BitVec 64 → Prop}
    (hR : ∀ o ∈ os, ∀ q, InRange (o.at tb).1 (o.at tb).2 q → ¬ R q) :
    StaticsReady S σ (os.map (·.at tb)) R m := by
  have hreg : ∀ o ∈ os, o.at tb ∈ imageRegions I tb := fun o hm => Obj.region (setupObj_in hI (ho hm))
  refine ⟨fun r hr => ?_, objs_pairwise hl hI ho hd, fun r hr q hq => ?_⟩
  · obtain ⟨o, hm, rfl⟩ := List.mem_map.mp hr
    exact ⟨(h.image _ (hreg o hm)).1, hl.noWrap (hreg o hm), hl.got (hreg o hm)⟩
  · obtain ⟨o, hm, rfl⟩ := List.mem_map.mp hr
    have hb := h.byte hs (hreg o hm) hq
    exact ⟨hb.2.2, hb.2.1, hR o hm q hq⟩

/-! ## The first call -/

/-- **The addresses at a call**, from the image. -/
theorem CallImage.imageLink {n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    (h : CallImage I σ tb off n unit R buf cap m) (hp : addrOf hrkPathError ≠ 0) : ImageLink I tb :=
  ⟨h.link, h.held.cellsNoWrap, h.held.cellsGot, h.held.cellsOff, h.held.cellsApart, hp⟩

/-- **The process before its first call has no pool.** -/
theorem ColdAt.of_loaded {n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    (h : LoadedImage I σ tb off n unit R buf cap m) (hS : HasStatics I) (hP : ProcessStart σ tb off m.dmem)
    (hr : RtAt rt σ m.dmem) (hh : HoleUnmapped m.dmem) : ColdAt I rt σ tb off scratchEmpty m where
  run := hr
  once := once_at h hS.pool
  std := h.first.std
  worker := h.first.worker
  threads := hP.workers
  scratch := scratch_cold h hS hP
  panic := h.first.panic
  random := h.first.random
  file := h.file
  loader := h.loader
  image r hr := by
    have key : Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q :=
      (List.mem_append.mp hr).elim (h.held.held r) (h.held.cells r)
    exact ⟨key.1, fun q hq => ⟨(key.2 q hq).1, (key.2 q hq).2.1⟩⟩
  hole := hh

end

end

#guard_axioms setup_sub_prove
#guard_axioms obj_apart
#guard_axioms staticsReady_of
#guard_axioms ColdAt.of_loaded

end ProverAsm.Contract.Prove.EntryImage
