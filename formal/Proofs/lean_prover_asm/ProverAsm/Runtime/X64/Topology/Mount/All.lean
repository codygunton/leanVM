module

public import ProverAsm.Runtime.X64.Topology.Stat.OpenAny
public import ProverAsm.Runtime.X64.Topology.Mount.Start
public import ProverAsm.Runtime.X64.Topology.Mount.Up
public import ProverAsm.Runtime.X64.Topology.PathBack.AsPathSpec
public import ProverAsm.Runtime.X64.Topology.PathBack.ParseSpec
public import ProverAsm.Runtime.X64.Topology.PathFwd.Eq
public import ProverAsm.Runtime.X64.Topology.PathFwd.NextEntry
public import ProverAsm.Runtime.X64.Topology.PathFwd.StartsWith
public import ProverAsm.Runtime.X64.Topology.PathFwd.StripPrefix
public import ProverAsm.Runtime.X64.Topology.Read.FinishGrow
public import ProverAsm.Runtime.X64.Topology.Read.Reserve
public import ProverAsm.Runtime.X64.Topology.Stat.OpenC
public import ProverAsm.Runtime.X64.Topology.Str.Memchr
public import ProverAsm.Runtime.X64.Topology.Str.SplitBack
public import ProverAsm.Runtime.X64.Topology.Str.ToVec
public import ProverAsm.Runtime.X64.Topology.Str.Trim
public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Spec
public import ProverAsm.Heavy

/-!
# `find_mountpoint`, with its callees' code

`mount_deps`: the callees' contracts, each proved from where its code is. **`find_mount_all`** is `find_mountpoint`'s contract with no
hypothesis on pinned code left but the code's addresses (`MountCode`): `MountLibc` is the C library's.

The stack, `Sc` bytes for each function of the C library:

| Function | Its frame and its callees' |
|---|---|
| `File::open_c` | `80 + Sc` |
| `do_reserve_and_handle` | `64 +` (`finish_grow`: `80 + Sc`) |
| `to_vec` | `48 + Sc` |
| `next_back` | `128 + Sc` |
| `_starts_with` | `448 +` the larger of `next`'s `32` and `eq`'s `32 + Sc` |
| `_strip_prefix` | `528 +` the largest of these and `as_path`'s `200` |
| `find_mountpoint` | `656 +` the largest, `728 + Sc` |
-/

namespace ProverAsm.Runtime.Topo.Mount

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le

@[expose] public section

/-- **The code** of `find_mountpoint` and its callees, each at some address. -/
structure MountCode [Host] : Prop where
  find : ∃ k, NativeRustcX64.Placed FindMountpoint.code k
  openC : ∃ k, NativeRustcX64.Placed FileOpenC.code k
  intr : ∃ k, NativeRustcX64.Placed IsInterrupted.code k
  reserve : ∃ k, NativeRustcX64.Placed ReserveStd.code k
  grow : ∃ k, NativeRustcX64.Placed FinishGrowStd.code k
  utf8 : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Isa.ConvertsFromUtf8.code k
  trim : ∃ k, NativeRustcX64.Placed TrimStd.code k
  memchr : ∃ k, NativeRustcX64.Placed MemchrAligned.code k
  split : ∃ k, NativeRustcX64.Placed SplitNextBack.code k
  strip : ∃ k, NativeRustcX64.Placed PathStripPrefix.code k
  starts : ∃ k, NativeRustcX64.Placed PathStartsWith.code k
  next : ∃ k, NativeRustcX64.Placed PathNext.code k
  eq : ∃ k, NativeRustcX64.Placed PathComponentEq.code k
  asPath : ∃ k, NativeRustcX64.Placed PathAsPath.code k
  parse : ∃ k, NativeRustcX64.Placed PathParseBack.code k
  toVec : ∃ k, NativeRustcX64.Placed ToVecU8.code k

/-- **What `find_mountpoint` takes of the C library**, `S` bytes of stack for each function and `errno` at `e`. -/
structure MountLibc [Host] (rt : Runtime) (S : Nat) (e : BitVec 64) : Prop where
  file : IoLibc rt S e
  close : CloseSpec rt S
  malloc : MallocSpec rt S
  realloc : ReallocSpec rt S
  free : FreeSpec rt S
  memcpy : MemcpySpec rt S
  bcmp : BcmpSpecDf S

end

public section

variable [Host] {rt : Runtime} {S S0 Sc : Nat} {tb e : BitVec 64}

/-- `is_interrupted`. -/
theorem intr_spec {k : Nat} (hp : NativeRustcX64.Placed IsInterrupted.code k) : IntrSpec := fun m hs ↦
  intr_ok hp (st := ⟨m, _⟩) rfl hs fun st' h1 h2 h3 h4 h5 h6 ↦ .done _ ⟨h1, h2, h3,
    fun r hr hsp ↦ h4 r hsp (by rintro rfl; exact absurd hr (by decide)), h5, h6⟩

/-- **Every callee of `find_mountpoint` meets its contract**, with `S0` bytes of stack for each. -/
theorem mount_deps (hC : MountCode) (hL : MountLibc rt Sc e) (hS : 728 + Sc ≤ S0) : MountDeps rt S0 tb e := by
  obtain ⟨-, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩, ⟨_, h8⟩, ⟨_, h9⟩, ⟨_, h10⟩, ⟨_, h11⟩,
    ⟨_, h12⟩, ⟨_, h13⟩, ⟨_, h14⟩, ⟨_, h15⟩⟩ := hC
  have hle : Sc ≤ S0 := by omega
  have hnext : PathFwd.NextSpec (32 + Sc) :=
    PathNext.next_spec h11 (h11.label (j := 0) rfl) (Nat.le_add_right _ _)
  have heq : PathFwd.EqSpec (32 + Sc) :=
    ComponentEq.eq_spec h12 (h12.label (j := 0) rfl) hL.bcmp (Nat.le_refl _)
  have hpath : PathBack.AsPathMem 200 :=
    PathBack.AsPath.asPath_mem (S0 := 8) h13 (PathBack.Parse.parse_spec h14 (Nat.le_refl 8)) (by decide)
  exact
    { read := read_up hL.file.read hle
      errno := errno_up hL.file.errno hle
      close := close_up hL.close hle
      malloc := hL.malloc.up hle
      free := hL.free.up hle
      memcpy := hL.memcpy.up hle
      bcmp := hL.bcmp.up hle
      opens := Stat.OpenC.open_c_spec h1 h2 hL.file (by omega)
      intr := intr_spec h2
      reserve := Reserve.reserve_spec h3 (FinishGrow.finishGrow_spec h4 hL.malloc hL.realloc (Nat.le_refl _)) (by omega)
      utf8 := ProverX64V3Clmul.Shim.Start.FromUtf8.fromUtf8_spec h5
      trim := Trim.trim_spec h6 (by omega)
      memchr := Memchr.memchr_spec h7
      done := SplitBack.split_done_spec h8 (by omega)
      back := SplitBack.split_back_spec h8 hL.bcmp (by omega)
      strip := StripPrefix.strip_prefix_spec (S' := 32 + Sc) (A := 200)
        ⟨hnext, heq, hpath, by omega, by omega, by omega⟩ h9 (h9.label (j := 0) rfl) rt
      starts := StartsWith.starts_with_spec (S' := 32 + Sc) ⟨hnext, heq, by omega, by omega⟩ h10
        (h10.label (j := 0) rfl) rt
      toVec := ToVec.to_vec_spec h15 hL.malloc hL.memcpy (by omega) }

/-- **`find_mountpoint`**, `1384` bytes of stack besides the C library's `Sc`. -/
theorem find_mount_all (hC : MountCode) (hL : MountLibc rt Sc e) (hS : 1384 + Sc ≤ S) : FindMountSpec rt S tb :=
  let ⟨_, hp⟩ := hC.find
  find_mount_spec (tb := tb) hp (mount_deps hC hL (Nat.le_refl _)) (by omega) (by omega)

#guard_axioms mount_deps
#guard_axioms find_mount_all

end

end ProverAsm.Runtime.Topo.Mount
