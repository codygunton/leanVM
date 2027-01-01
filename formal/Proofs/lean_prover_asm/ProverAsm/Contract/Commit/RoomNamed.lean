module

public import ProverAsm.Contract.Commit.RoomRealloc
public import ProverAsm.Runtime.X64.NullFrom

/-!
# The C library's allocations with the cause of a null answer

From the contracts of `malloc`, `calloc` and `realloc`: `MallocVia`, `CallocVia`, `ReallocVia` and `RoomsVia` with `NullFrom s0` for a null
answer. A call at a state that no run from `s0` reaches ends there. So a proof from `s0` has each failure with its call.
-/

namespace ProverAsm.Contract.Commit.Room

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {S n : Nat} (s0 : MachineState)

/-- A return state of a call entered at `e`, which a run from `s0` reaches, with `0` in RAX. -/
private theorem nullFrom_of {l : Label} {m : MachineData} {s : MachineState} (hr : Reaches s0 ⟨m, Kraken.label! l⟩)
    (hrs : Reaches ⟨m, Kraken.label! l⟩ s) (hpc : s.pc = retOf m) (hrsp : rspOf s.data = rspOf m + 8#64) (h0 : reg s.data .rax = 0) :
    NullFrom s0 l ⟨s.data, retOf m⟩ :=
  ⟨⟨m, Kraken.label! l⟩, ⟨hr, rfl, rfl⟩, by rw [← hpc]; exact hrs, hrsp, h0⟩

theorem mallocVia_from (h : MallocSpec rt S) (hn : 0 < n) : MallocVia rt rt (NullFrom s0 "malloc") (fun s ↦ ¬ Reaches s0 s) S n :=
  fun σ m hm ↦ by
    by_cases hr : Reaches s0 ⟨m, Kraken.label! "malloc"⟩
    · exact (eventually_reaches (mallocTo_of h hn σ m hm)).mono fun s ⟨⟨h1, h2, ⟨h3, _⟩, h4⟩, hrs⟩ ↦
        .inl ⟨h1, h2, ⟨h3, fun h0 ↦ nullFrom_of s0 hr hrs h1 h2 h0⟩, h4⟩
    · exact .done _ (.inr hr)

theorem callocVia_from (h : CallocSpec rt S) (hn : 0 < n) : CallocVia rt rt (NullFrom s0 "calloc") (fun s ↦ ¬ Reaches s0 s) S n :=
  fun σ m hm ↦ by
    by_cases hr : Reaches s0 ⟨m, Kraken.label! "calloc"⟩
    · exact (eventually_reaches (callocTo_of h hn σ m hm)).mono fun s ⟨⟨h1, h2, ⟨h3, _⟩, h4⟩, hrs⟩ ↦
        .inl ⟨h1, h2, ⟨h3, fun h0 ↦ nullFrom_of s0 hr hrs h1 h2 h0⟩, h4⟩
    · exact .done _ (.inr hr)

theorem reallocVia_from (h : ReallocSpec rt S) (hn : 0 < n) : ReallocVia rt rt (NullFrom s0 "realloc") (fun s ↦ ¬ Reaches s0 s) S n :=
  fun σ n0 m hm ↦ by
    by_cases hr : Reaches s0 ⟨m, Kraken.label! "realloc"⟩
    · exact (eventually_reaches (reallocTo_of h hn σ n0 m hm)).mono fun s ⟨⟨h1, h2, ⟨σ', h3, hk⟩, h4⟩, hrs⟩ ↦
        .inl ⟨h1, h2, ⟨σ', h3.imp_left fun ⟨h0, _, hp⟩ ↦ ⟨h0, nullFrom_of s0 hr hrs h1 h2 h0, hp⟩, hk⟩, h4⟩
    · exact .done _ (.inr hr)

theorem posixMemalignVia_from (h : PosixMemalignSpec rt S) (align n : Nat) :
    PosixMemalignVia rt rt (FailedFrom s0 "posix_memalign") (fun s ↦ ¬ Reaches s0 s) S align n :=
  fun σ m hm ↦ by
    by_cases hr : Reaches s0 ⟨m, Kraken.label! "posix_memalign"⟩
    · refine (eventually_reaches (posixMemalignTo_of h align n σ m hm)).mono fun s ⟨⟨h1, h2, ⟨h3, _⟩, h4⟩, hrs⟩ ↦
        .inl ⟨h1, h2, ⟨h3, fun h0 ↦ ⟨⟨m, Kraken.label! "posix_memalign"⟩, ⟨hr, rfl, rfl⟩, ?_, h2, ?_⟩⟩, h4⟩
      · rw [← h1]; exact hrs
      · unfold allocFails; rwa [ite_eq_left rfl]
    · exact .done _ (.inr hr)

/-- **The C library's allocations, each failure with its call.** -/
theorem allocsVia_from (hm : MallocSpec rt S) (hp : PosixMemalignSpec rt S) : AllocsVia rt (FailedFrom s0) (fun s ↦ ¬ Reaches s0 s) S :=
  ⟨fun _ hn σ m h ↦ (mallocVia_from s0 hm hn σ m h).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, ⟨h3, h4⟩, h5⟩ ↦
      ⟨h1, h2, ⟨h3, fun h0 ↦ (h4 h0).failed (by decide)⟩, h5⟩,
    fun align n ↦ posixMemalignVia_from s0 hp align n⟩

/-- **The runtime's allocations, each null answer with its call.** -/
theorem roomsVia_from (hm : MallocSpec rt S) (hc : CallocSpec rt S) : RoomsVia (fun _ ↦ rt) (NullFrom s0) (fun s ↦ ¬ Reaches s0 s) S :=
  ⟨fun _ ↦ Weaker.rfl, fun _ _ hn ↦ mallocVia_from s0 hm hn, fun _ _ hn ↦ callocVia_from s0 hc hn⟩

end

end ProverAsm.Contract.Commit.Room
