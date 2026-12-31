module

public import ProverX64V3Clmul.Runtime.RealRun.TopoImage
public import ProverX64V3Clmul.Runtime.RealRun.Rows.COnce

/-!
# C12.07: `TOPOLOGY`'s setup in a first call, on a record

`coldTopologyReturn`: from the entry of `TOPOLOGY`'s setup with `ColdTopology rt S tb σ m` (its `Once` word the image's `3`), under `SetupCode`, `SetupLibc`, `2400 + Sc ≤ S`,
`addrOf topologyLabel ≠ 0` and `FewTopology`, the call returns or is at a `TopoStop`. One stop: the first arrival at the setup's entry.

**Variables**: `rt` is free; `tb` is the arriving thread's FS base (`σ.tls 0`, and the first of the record's threads); `σ = Stop.σT` (`Stop.σ`, with the program's thread-locals `KEYS` and `SPAWN_HOOKS` taken out of the runtime's memory: they lie in the C library's regions); `Sc = libStack`, `S = 2400 + Sc`; `m` is the stop's state;
`e` (errno), `R`, `M`: the contracts' ghosts, not in a record. The record is at the first arrival: the `Once` word is `3`.

`ColdTopology.image` is `not checked`: two of the nineteen parts of `TopoImage` are on `KEYS`' `tls_index`, which has no address when the linker relaxed the access; the other
seventeen are one check, `+ TopoImage but its two parts on KEYS' tls_index` (`topoImage_of_rest` shows that the check leaves out exactly those two).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Runtime

@[expose] public section

/-- The stack of the setup's callees. -/
def topoSc : Nat := libStack

/-- The stack of `ColdTopology`: `2400 + Sc`. -/
def topoS : Nat := 2400 + topoSc

/-- The symbol of `TOPOLOGY`'s setup. -/
def topoSym : String := topologyInitLabel

/-- The arriving thread's block of thread-local storage. -/
def _root_.ProverX64V3Clmul.Runtime.RealRun.Stop.tbOf (s : Stop) : BitVec 64 := BitVec.ofNat 64 s.thread.fsBase

/-- `TOPOLOGY`'s address. -/
def topoA [Kraken.Labels] : BitVec 64 := addrOf topologyLabel

/-- The program's thread-locals that the setup names, which lie in the C library's regions: `KEYS` and `SPAWN_HOOKS`. -/
def topoTl [Kraken.Labels] (tb : BitVec 64) : List (BitVec 64 × Nat) := [(tb + addrOf keysDtpoffLabel, 24), (spawnHooksCell tb, 16)]

end

public section

section
variable [Kraken.Labels]

/-- **`ColdTopology.off`** from its checks. -/
theorem topoOff_of {R : Rec} {s : Stop} {tl : List (BitVec 64 × Nat)} {S : Nat} (ho : ownedOffTB R s tl S (addrOf topologyLabel) 24 = true)
    (hr : regionsApartB [(addrOf topologyLabel, 24)] hrkReads = true) :
    ∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet s.data S p ∧ ¬ (s.σT R tl).own p ∧ ∀ r ∈ hrkReads, ¬ InRange r.1 r.2 p :=
  fun p hp ↦ let t := ownedOffT_of ho p hp
    ⟨t.2, t.1, fun r hr' hin ↦ regionsApart_of hr p ⟨_, List.mem_singleton_self _, hp⟩ ⟨r, hr', hin⟩⟩

omit [Kraken.Labels] in
theorem regions_cons {a : BitVec 64 × Nat} {rs : List (BitVec 64 × Nat)} {p : BitVec 64}
    (h : InRange a.1 a.2 p ∨ ∃ r ∈ rs, InRange r.1 r.2 p) : InRegions (a :: rs) p := by
  rcases h with h | ⟨r, hr, hin⟩
  · exact ⟨a, List.mem_cons_self .., h⟩
  · exact ⟨r, List.mem_cons_of_mem _ hr, hin⟩

end

end

@[expose] public section

/-- **C12.07, `coldTopologyReturn`.** -/
def rowC1207 : Row where
  id := "C12.07"
  thm := "Deployment.C12.Target.coldTopologyReturn"
  work := ["C12.07"]
  stops := [{ id := topoSym, sym := some topoSym }]
  premises :=
    let e := topoSym
    let g := fun (s : Stop) ↦ s!"S = {topoS}, Sc = {topoSc}, tb = {s.tbOf.toNat}"
    [{ name := "SetupCode", stops := [e]
       check := fun c ↦ c.at e fun _ ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf setupCodeB "a function of SetupCode, MountCode or FmtPlaced is not placed", "") },
     .notChecked "SetupLibc" "a contract of the C library and the kernel over all states",
     atStop e "le" (fun _ ↦ decide (2400 + topoSc ≤ topoS)) (fun _ ↦ "") s!"Sc = {topoSc}, S = {topoS}",
     atHost e "Ne" (fun h _ ↦ letI : Host := h; decide (topoA ≠ 0)) (fun h _ ↦ letI : Host := h; s!"addrOf topologyLabel = {topoA.toNat}"),
     .notChecked "FewTopology" "a premise on every run from the entry: no run makes a topology of 2^32 threads or more",
     { name := "ColdTopology.rt", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (rtPreB c.rcd s topoS) s!"rsp = {(s.reg .rsp).toNat}, live: {s.live.isSome}", s!"{g s}; {s.σText c.rcd}") },
     { name := "ColdTopology.main", stops := [e]
       check := fun c ↦ c.at e fun s ↦ (verdictOf (decide ((s.σ c.rcd).tls 0 = s.tbOf)) s!"tls 0 = {((s.σ c.rcd).tls 0).toNat}, fs_base = {s.thread.fsBase}", g s) },
     atHost e "ColdTopology.mapped" (fun h s ↦ letI : Host := h; mappedAtB s topoA 24) (fun h _ ↦ letI : Host := h; s!"{topoA.toNat}"),
     atHost e "ColdTopology.noWrap" (fun h _ ↦ letI : Host := h; noWrapB topoA 24) (fun h _ ↦ letI : Host := h; s!"{topoA.toNat}"),
     { name := "ColdTopology.off", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (ownedOffTB c.rcd s (topoTl s.tbOf) topoS topoA 24 && regionsApartB [(topoA, 24)] hrkReads) s!"{topoA.toNat}, rsp {(s.reg .rsp).toNat}", g s) },
     atHost e "ColdTopology.got" (fun h _ ↦ letI : Host := h; gotApartB topoA 24) (fun h _ ↦ letI : Host := h; s!"{topoA.toNat}"),
     atHost e "ColdTopology.fresh" (fun h s ↦ letI : Host := h; wordAtB s (topoA + 16#64) 4 3)
       (fun h s ↦ letI : Host := h; s!"the Once word is {wordVal s (topoA + 16#64) 4}"),
     { name := "ColdTopology.statics", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (staticsReadyB c.rcd s (topoTl s.tbOf) topoS (topoStatics s.tbOf) ((topoA, 24) :: hrkReads)) "a static is not ready", g s) },
     { name := "ColdTopology.kept", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (staticsReadyB c.rcd s (topoTl s.tbOf) topoS (topoKeptStatics s.tbOf) ((topoA, 24) :: topoStatics s.tbOf)) "a kept static is not ready", g s) },
     atHost e "ColdTopology.std" (fun h s ↦ letI : Host := h; stdUsableB s s.tbOf) (fun _ _ ↦ "a static of std is not usable") "",
     { name := "ColdTopology.vtable", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (onceVtableB c.rcd s (topoTl s.tbOf) topoS topoOnceVtableLabel topoOnceClosureLabel (topoA + 16#64)) "the vtable is not as asked", g s) },
     { name := "ColdTopology.random", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (randomInitB c.rcd s (topoTl s.tbOf) topoS) "RandomInit fails", g s) },
     .notChecked "ColdTopology.image" "two parts of TopoImage are on KEYS' tls_index, which has no address when the linker relaxed the access; the other 17 are the check `+ TopoImage but its two parts on KEYS' tls_index`",
     { name := "+ TopoImage but its two parts on KEYS' tls_index", stops := [e]
       check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
         (verdictOf (topoImageRestB c.rcd s (topoTl s.tbOf) topoS s.tbOf) "a part of TopoImage fails", g s) },
     atHost e "ColdTopology.errno" (fun h s ↦ letI : Host := h; onceErrnoB s topoS) (fun _ _ ↦ "the slot of __errno_location") "",
     atHost e "ColdTopology.errnoOff" (fun h _ ↦ letI : Host := h; apartB topoA 24 (gotAddr "__errno_location") 8) (fun _ _ ↦ "") "",
     atStop e "ColdTopology.df" dfB (fun _ ↦ "df is set"),
     atStop e "ColdTopology.align" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) (fun s ↦ s!"rsp {(s.reg .rsp).toNat}")]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
