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

`open_mount_spec`: `File::open_c` on `/proc/self/mountinfo`, from the kernel's `open64` of that file. `mount_deps`: the
callees' contracts, each proved from where its code is. **`find_mount_all`** is `find_mountpoint`'s contract with no
hypothesis on pinned code left but the code's addresses (`MountCode`): `MountLibc` is the C library's and the kernel's.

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

/-- **What `find_mountpoint` takes of the C library and the kernel**, `S` bytes of stack for each function and `errno`
at `e`. `file` is the hypothesis on `/proc/self/mountinfo`, which nothing here proves. -/
structure MountLibc [Host] {rt : Runtime} (R : Retries rt) (M : MountInfo rt) (S : Nat) (e : BitVec 64) : Prop where
  file : MountInfoLibc R M S e
  errno : ErrnoLocationSpec rt S e
  close : CloseSpec rt S
  malloc : MallocSpec rt S
  free : FreeSpec rt S
  memcpy : MemcpySpec rt S
  bcmp : BcmpSpec S
  df : DfKept

end

public section

variable [Host] {rt : Runtime} {R : Retries rt} {M : MountInfo rt} {S S0 Sc : Nat} {tb e : BitVec 64}

/-- `is_interrupted`. -/
theorem intr_spec {k : Nat} (hp : NativeRustcX64.Placed IsInterrupted.code k) : IntrSpec := fun m hs ↦
  intr_ok hp (st := ⟨m, _⟩) rfl hs fun st' h1 h2 h3 h4 h5 h6 ↦ .done _ ⟨h1, h2, h3,
    fun r hr hsp ↦ h4 r hsp (by rintro rfl; exact absurd hr (by decide)), h5, h6⟩

/-- **`open_c` of `/proc/self/mountinfo`**: the descriptor it gives reads the file. -/
theorem open_mount_spec {k ki : Nat} (hp : NativeRustcX64.Placed FileOpenC.code k) (hi : NativeRustcX64.Placed IsInterrupted.code ki)
    (hL : MountInfoOpenSpec R M S0 e) (hE : ErrnoLocationSpec rt S0 e) (hS : 80 + S0 ≤ S) : OpenMountSpec M S tb := by
  rintro σ m0 ⟨h1, h2, ⟨o1, o2, o3, o4⟩, h4, h5, h6⟩
  rw [show Kraken.label! openCLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have hlen : mountInfoPath.length = 20 + 1 := path_str.2
  have hb : Base rt S σ m0 := Base.of_pre ⟨h1.1.1.1, h1.1.1.2.1, h1.2.1.2.2.2.2.2.1, fun r hr ↦ (h1.2.1.2.2.2.2.1 r hr).1⟩
  have off : ∀ {a : BitVec 64} {n : Nat}, CallerBytes σ S m0 a n → OffNamed tb a n → OpenAny.Off S σ m0 a n :=
    fun hc hn ↦ ⟨hc.1, hc.2.1, fun i hi ↦ ⟨(hc.2.2 i hi).1, (hc.2.2 i hi).2, fun ⟨r, hr, hp⟩ ↦
      hn i hi (.inr (.inl ⟨r, List.mem_append_left _ hr, hp⟩))⟩⟩
  have hpath := off h4 h5
  have hpre : OpenAny.Pre rt S σ m0 :=
    { base := hb
      res := off h2.1.1 h2.2
      resGot := h2.1.2
      resReads := fun r hr ↦ apart_of_off (Nat.zero_lt_succ _) (Stat.OpenC.reads_pos r hr) h2.1.1.2.1
        (hb.reg r (List.mem_append_right _ hr)).1 fun i hi hp ↦
          h2.2 i hi (.inr (.inl ⟨r, List.mem_append_right _ hr, hp⟩))
      opt := off o1 o2
      resOpt := o3
      opts := Stat.OpenC.opt_words o4
      path := ⟨20, hlen ▸ hpath, (h6 20 (by omega)).trans
        (congrArg some (by decide +kernel : mountInfoPath[20]'(by decide +kernel) = 0))⟩ }
  have hL' : OpenAny.Calls R S0 e (fun d a ↦ BytesAt d a mountInfoPath)
      fun σ d fd ↦ ∃ bs, MountInfoOk bs ∧ M.Rest σ d fd bs := by
    refine ⟨hE, fun σ m ⟨a, ⟨n, b, b0⟩, c⟩ ↦ hL σ m ⟨a, ?_, c⟩,
      fun σ d d' fd ⟨bs, a, b⟩ h ↦ ⟨bs, a, M.frame _ _ _ _ _ b h⟩⟩
    have hn : mountInfoPath.length ≤ n + 1 := Classical.byContradiction fun hn ↦ by
      have h := (c n (by omega)).symm.trans b0
      exact (by decide +kernel : ∀ i < 20, mountInfoPath[i]? ≠ some 0) n (by omega)
        ((List.getElem?_eq_getElem (by omega)).trans h)
    exact ⟨fun i hi ↦ b.1 i (by omega), Nat.le_trans (Nat.add_le_add_left hn _) b.2.1, fun i hi ↦ b.2.2 i (by omega)⟩
  refine (OpenAny.open_gen (st := ⟨m0, Host.addrOf (k + 0)⟩) hS hp hi hL' rfl hpre fun σ m hr ↦ ?_).mono
    fun st ⟨g1, g2, σ', hr, g4, g5, g6⟩ ↦ .inl ⟨g1, g2, σ', ⟨⟨⟨g4, hr.keptOff.mono fun _ h ↦ .inl h⟩, hr.inv, hr.live, fun p hp ↦ ?_,
      fun p hp ↦ (hr.gift p hp).imp id .inl, hr.got, hr.thr⟩, fun p hp ↦ (hr.gift p hp).imp id .inl, fun L hL ↦ ⟨[], ?_⟩,
      fun _ hb ↦ (nomatch hb), hr.hole, g5, fun _ h ↦ .inl (hr.liveEq ▸ h)⟩, ?_⟩
  · intro i hi
    exact (hr.get_eq (hpath.1 i hi) (hpath.2.2 i hi).1 (hpath.not_wo hb hi)).trans (h6 i hi)
  · refine hr.same p fun h ↦ hp ?_
    rcases h with h | ((h | h) | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl (.inr h))))
    · exact .inr (.inr (.inl (.inl (.inl h))))
    · exact .inr (.inr (.inr h))
  · rw [hr.liveEq]
    exact hL
  · refine g6.symm.imp (fun ⟨w1, v, hv, w2⟩ ↦ ⟨w1, v, ?_, w2⟩) fun ⟨w1, fd, w2, bs, w3, w4⟩ ↦ ⟨w1, fd, bs, w2, w3, w4⟩
    unfold IoErrOk
    omega

/-- **Every callee of `find_mountpoint` meets its contract**, with `S0` bytes of stack for each. -/
theorem mount_deps (hC : MountCode) (hL : MountLibc R M Sc e) (hS : 728 + Sc ≤ S0) : MountDeps R M S0 tb e := by
  obtain ⟨-, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h4⟩, ⟨_, h5⟩, ⟨_, h6⟩, ⟨_, h7⟩, ⟨_, h8⟩, ⟨_, h9⟩, ⟨_, h10⟩, ⟨_, h11⟩,
    ⟨_, h12⟩, ⟨_, h13⟩, ⟨_, h14⟩, ⟨_, h15⟩⟩ := hC
  have hle : Sc ≤ S0 := by omega
  have hnext : PathFwd.NextSpec (32 + Sc) :=
    PathNext.next_spec h11 (h11.label (j := 0) rfl) (Nat.le_add_right _ _)
  have heq : PathFwd.EqSpec (32 + Sc) :=
    ComponentEq.eq_spec h12 (h12.label (j := 0) rfl) hL.df hL.bcmp (Nat.le_refl _)
  have hpath : PathBack.AsPathMem 200 :=
    PathBack.AsPath.asPath_mem (S0 := 8) h13 (PathBack.Parse.parse_spec h14 (Nat.le_refl 8)) (by decide)
  exact
    { file := mountLibc_up hL.file hle
      errno := errno_up hL.errno hle
      close := close_up hL.close hle
      malloc := hL.malloc.up hle
      free := hL.free.up hle
      memcpy := hL.memcpy.up hle
      bcmp := hL.bcmp.up hle
      df := hL.df
      opens := open_mount_spec h1 h2 hL.file.open64 hL.errno (by omega)
      intr := intr_spec h2
      reserve := fun fd bs ↦ Reserve.reserve_spec h3 (FinishGrow.finishGrow_spec h4 (malloc_with hL.file.malloc fd bs)
        (realloc_with hL.file.realloc fd bs) (Nat.le_refl _)) (by omega)
      utf8 := ProverX64V3Clmul.Shim.Start.FromUtf8.fromUtf8_spec h5
      trim := fun _ ↦ Trim.trim_spec h6 (by omega)
      memchr := fun _ ↦ Memchr.memchr_spec h7
      done := fun _ ↦ SplitBack.split_done_spec h8 (by omega)
      back := fun _ ↦ SplitBack.split_back_spec h8 hL.df hL.bcmp (by omega)
      strip := StripPrefix.strip_prefix_spec (S' := 32 + Sc) (A := 200)
        ⟨hnext, heq, hpath, by omega, by omega, by omega⟩ h9 (h9.label (j := 0) rfl)
      starts := StartsWith.starts_with_spec (S' := 32 + Sc) ⟨hnext, heq, by omega, by omega⟩ h10
        (h10.label (j := 0) rfl)
      toVec := ToVec.to_vec_spec h15 hL.malloc hL.memcpy (by omega) }

/-- **`find_mountpoint`**, `1384` bytes of stack besides the C library's `Sc`. -/
theorem find_mount_all (hC : MountCode) (hL : MountLibc R M Sc e) (hS : 1384 + Sc ≤ S) : FindMountSpec rt S tb :=
  let ⟨_, hp⟩ := hC.find
  find_mount_spec (tb := tb) hp (mount_deps hC hL (Nat.le_refl _)) (by omega) (by omega)

#guard_axioms open_mount_spec
#guard_axioms mount_deps
#guard_axioms find_mount_all

end

end ProverAsm.Runtime.Topo.Mount
