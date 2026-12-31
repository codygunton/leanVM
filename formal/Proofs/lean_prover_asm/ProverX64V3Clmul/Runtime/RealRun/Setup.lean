module

public import ProverX64V3Clmul.Runtime.RealRun.Pool
public import ProverX64V3Clmul.Runtime.RealRun.Rows.PKit
public import Bridge.ProverX64V3Clmul.Code.Runtime.DeviceInit
public import Bridge.ProverX64V3Clmul.Code.Runtime.CStringFromVec
public import Bridge.ProverX64V3Clmul.Code.Runtime.CStringNew
public import Bridge.ProverX64V3Clmul.Code.Runtime.CStrOpen
public import Bridge.ProverX64V3Clmul.Code.Runtime.CStrStat
public import Bridge.ProverX64V3Clmul.Code.Runtime.TryStatx
public import Bridge.ProverX64V3Clmul.Code.Runtime.FsMetadata
public import Bridge.ProverX64V3Clmul.Code.Runtime.DecodeErrorKind
public import Bridge.ProverX64V3Clmul.Code.Runtime.FsExists
public import Bridge.ProverX64V3Clmul.Code.Runtime.BufferCapacity
public import Bridge.ProverX64V3Clmul.Code.Runtime.SmallProbeRef
public import Bridge.ProverX64V3Clmul.Code.Runtime.SmallProbeFile
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReadToEnd
public import Bridge.ProverX64V3Clmul.Code.Runtime.FileReadToString
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReadToStringInner
public import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupQuotaV1
public import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupMount0
public import Bridge.ProverX64V3Clmul.Code.Runtime.CgroupMount1
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathNextBack
public import Bridge.ProverX64V3Clmul.Code.Runtime.OsStrBoundary
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathBufPop
public import Bridge.ProverX64V3Clmul.Code.Runtime.FindMountpoint
public import Bridge.ProverX64V3Clmul.Code.Runtime.FileOpenC
public import Bridge.ProverX64V3Clmul.Code.Runtime.IsInterrupted
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveStd
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowStd
public import Bridge.ProverX64V3Clmul.Code.Runtime.TrimStd
public import Bridge.ProverX64V3Clmul.Code.Runtime.MemchrAligned
public import Bridge.ProverX64V3Clmul.Code.Runtime.SplitNextBack
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathStripPrefix
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathStartsWith
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathNext
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathComponentEq
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathAsPath
public import Bridge.ProverX64V3Clmul.Code.Runtime.PathParseBack
public import Bridge.ProverX64V3Clmul.Code.Runtime.ToVecU8
public import Bridge.ProverX64V3Clmul.Code.Runtime.FormatInner
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWrite
public import Bridge.ProverX64V3Clmul.Code.Runtime.StringWriteStr
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveAlloc
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPad
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtPadIntegral
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtWritePrefix
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrVerifier
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtStrCore
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtString
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtUsize
public import Bridge.ProverX64V3Clmul.Code.Runtime.FmtU32
public import Bridge.ProverX64V3Clmul.Code.Std.TrimMatchesIsWhitespace
public import Bridge.ProverX64V3Clmul.Code.Std.StringString2
public import Bridge.ProverX64V3Clmul.Code.Std.HasherWrite
public import Bridge.ProverX64V3Clmul.Code.Std.MakeHasherClosure0
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal3
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow3
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
public import Bridge.ProverX64V3Clmul.Code.Isa.ErrorError
public import Bridge.ProverX64V3Clmul.Code.Isa.ConvertsFromUtf8
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure02
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverAsm.Statement.Runtime.Setup

/-!
# What the cold setups read, at a stop: placed code, statics, `StdUsable`, vtables

Shared by C12.07 (`TOPOLOGY`'s setup), C12.08 (`POOL`'s) and P.05. Each check with the lemma that its `true` gives the premise (`x_of`):

- `setupCodeB` (`setupCode_of`): `SetupCode`, each of its 63 functions placed on the record's host.
- `staticsReadyB` (`staticsReady_of`): `StaticsReady S σ rs R m`, the regions `rl` for `R`.
- `stdUsableB` (`stdUsable_of`): `StdUsable tb m.dmem`.
- `onceVtableB` (`onceVtable_of`): `OnceVtable S σ vt cl word m`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)

@[expose] public section

/-- The functions of `SetupCode`, of `MountCode` and of `FmtPlaced`. -/
def setupCodes : List (List Directive) := [
  ProverX64V3Clmul.Pool.TopologyTopologyClosure0.code,
  ProverX64V3Clmul.Pool.TopologyTopologyClosure02.code,
  ProverX64V3Clmul.Pool.TopologyPerfCores.code,
  ProverX64V3Clmul.Isa.RustcRustAlloc.code,
  ProverX64V3Clmul.Isa.OnceCall.code,
  ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code,
  ProverX64V3Clmul.Isa.ErrorError.code,
  ProverX64V3Clmul.Runtime.DeviceInit.code,
  ProverX64V3Clmul.Runtime.CStringFromVec.code,
  ProverX64V3Clmul.Runtime.CStringNew.code,
  ProverX64V3Clmul.Runtime.CStrOpen.code,
  ProverX64V3Clmul.Runtime.CStrStat.code,
  ProverX64V3Clmul.Runtime.TryStatx.code,
  ProverX64V3Clmul.Runtime.FsMetadata.code,
  ProverX64V3Clmul.Runtime.DecodeErrorKind.code,
  ProverX64V3Clmul.Runtime.FsExists.code,
  ProverX64V3Clmul.Runtime.BufferCapacity.code,
  ProverX64V3Clmul.Runtime.SmallProbeRef.code,
  ProverX64V3Clmul.Runtime.SmallProbeFile.code,
  ProverX64V3Clmul.Runtime.ReadToEnd.code,
  ProverX64V3Clmul.Runtime.FileReadToString.code,
  ProverX64V3Clmul.Runtime.ReadToStringInner.code,
  ProverX64V3Clmul.Runtime.CgroupQuotaV1.code,
  ProverX64V3Clmul.Runtime.CgroupMount0.code,
  ProverX64V3Clmul.Runtime.CgroupMount1.code,
  ProverX64V3Clmul.Runtime.PathNextBack.code,
  ProverX64V3Clmul.Runtime.OsStrBoundary.code,
  ProverX64V3Clmul.Runtime.PathBufPop.code,
  ProverX64V3Clmul.Std.TrimMatchesIsWhitespace.code,
  ProverX64V3Clmul.Std.StringString2.code,
  ProverX64V3Clmul.Std.HasherWrite.code,
  ProverX64V3Clmul.Std.MakeHasherClosure0.code,
  ProverX64V3Clmul.Std.AllocGlobal3.code,
  ProverX64V3Clmul.Std.RawVecInnerFinishGrow3.code,
  ProverX64V3Clmul.Runtime.FindMountpoint.code,
  ProverX64V3Clmul.Runtime.FileOpenC.code,
  ProverX64V3Clmul.Runtime.IsInterrupted.code,
  ProverX64V3Clmul.Runtime.ReserveStd.code,
  ProverX64V3Clmul.Runtime.FinishGrowStd.code,
  ProverX64V3Clmul.Isa.ConvertsFromUtf8.code,
  ProverX64V3Clmul.Runtime.TrimStd.code,
  ProverX64V3Clmul.Runtime.MemchrAligned.code,
  ProverX64V3Clmul.Runtime.SplitNextBack.code,
  ProverX64V3Clmul.Runtime.PathStripPrefix.code,
  ProverX64V3Clmul.Runtime.PathStartsWith.code,
  ProverX64V3Clmul.Runtime.PathNext.code,
  ProverX64V3Clmul.Runtime.PathComponentEq.code,
  ProverX64V3Clmul.Runtime.PathAsPath.code,
  ProverX64V3Clmul.Runtime.PathParseBack.code,
  ProverX64V3Clmul.Runtime.ToVecU8.code,
  ProverX64V3Clmul.Runtime.FormatInner.code,
  ProverX64V3Clmul.Runtime.FmtWrite.code,
  ProverX64V3Clmul.Runtime.StringWriteStr.code,
  ProverX64V3Clmul.Runtime.ReserveAlloc.code,
  ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code,
  ProverX64V3Clmul.Runtime.FmtPad.code,
  ProverX64V3Clmul.Runtime.FmtPadIntegral.code,
  ProverX64V3Clmul.Runtime.FmtWritePrefix.code,
  ProverX64V3Clmul.Runtime.FmtStrVerifier.code,
  ProverX64V3Clmul.Runtime.FmtStrCore.code,
  ProverX64V3Clmul.Runtime.FmtString.code,
  ProverX64V3Clmul.Runtime.FmtUsize.code,
  ProverX64V3Clmul.Runtime.FmtU32.code]

/-- Each function of `setupCodes` is placed on the host. -/
def setupCodeB [Host] : Bool := setupCodes.all placedB

/-- **The runtime's state with the program's thread-locals `tl` taken out of its memory**: `Stop.σ`, and no byte of `tl` owned. -/
def Stop.σT (R : Rec) (s : Stop) (tl : List (BitVec 64 × Nat)) : RtState where
  own := fun p ↦ (s.σ R).own p ∧ ¬ InRegions tl p
  live := (s.σ R).live
  tls := (s.σ R).tls
  thr := (s.σ R).thr
  arg := (s.σ R).arg

/-- The `n` bytes from `a` are off the chosen runtime's memory, or inside `tl`; and off the stack and the return address. -/
def ownedOffTB (R : Rec) (s : Stop) (tl : List (BitVec 64 × Nat)) (S : Nat) (a : BitVec 64) (n : Nat) : Bool :=
  (regionsApartB [(a, n)] (s.ownRanges R) || insideB a n tl) && offStackB s S [(a, n)]

section
variable [Kraken.Labels]

/-- `StaticsReady S σ rs R` at the stop, the bytes `R` the regions `rl`. -/
def staticsReadyB (R : Rec) (s : Stop) (tl : List (BitVec 64 × Nat)) (S : Nat) (rs rl : List (BitVec 64 × Nat)) : Bool :=
  rs.all (fun r ↦ mappedAtB s r.1 r.2 && noWrapB r.1 r.2 && gotApartB r.1 r.2) &&
    decide (rs.Pairwise fun r r' ↦ apartB r.1 r.2 r'.1 r'.2 = true) &&
    rs.all fun r ↦ ownedOffTB R s tl S r.1 r.2 && regionsApartB [r] rl

/-- `StdUsable tb` at the stop. -/
def stdUsableB (s : Stop) (tb : BitVec 64) : Bool :=
  wordAtB s (addrOf envLockLabel) 4 0 &&
    (wordAtB s (addrOf minStackDlsymLabel) 8 1 || wordAtB s (addrOf minStackDlsymLabel) 8 0 ||
      wordAtB s (addrOf minStackDlsymLabel) 8 (addrOf minStackFnLabel).toNat) &&
    wordAtB s (spawnHooksCell tb) 8 0 &&
    (wordAtB s (spawnHooksCell tb + 8#64) 1 0 || wordAtB s (spawnHooksCell tb + 8#64) 1 1) &&
    (wordAtB s (addrOf spawnMinLabel) 8 0 || wordAtB s (addrOf spawnMinLabel) 8 (2097152 + 1))

/-- `OnceVtable S σ vt cl word m` at the stop. -/
def onceVtableB (R : Rec) (s : Stop) (tl : List (BitVec 64 × Nat)) (S : Nat) (vt cl : Label) (word : BitVec 64) : Bool :=
  wordAtB s (addrOf vt + 32#64) 8 (Kraken.label! cl).toBitVec.toNat && noWrapB (addrOf vt + 32#64) 8 &&
    ownedOffTB R s tl S (addrOf vt + 32#64) 8 && noWrapB word 4 && apartB (addrOf vt + 32#64) 8 word 4

end

end

public section

theorem placedAll_of [Host] {l : List (List Directive)} (h : l.all placedB = true) : ∀ F ∈ l, ∃ k, Placed F k :=
  fun F hF ↦ placed_of (List.all_eq_true.mp h F hF)

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem ownedOffT_of {R : Rec} {s : Stop} {tl : List (BitVec 64 × Nat)} {S : Nat} {a : BitVec 64} {n : Nat}
    (h : ownedOffTB R s tl S a n = true) : ∀ p, InRange a n p → ¬ (s.σT R tl).own p ∧ ¬ scratchRet s.data S p := by
  simp only [ownedOffTB, Bool.and_eq_true, Bool.or_eq_true] at h
  intro p hp
  refine ⟨fun ho ↦ ?_, offStack_of h.2 p ⟨_, List.mem_singleton_self _, hp⟩⟩
  rcases h.1 with h1 | h1
  · exact regionsApart_of h1 p ⟨_, List.mem_singleton_self _, hp⟩ ho.1.1
  · exact ho.2 (inside_of h1 hp)

/-- **`rtPreB` gives `RtPre` for `Stop.σT`** too, given its invariant: it owns less. -/
theorem rtPreT_of {R : Rec} {s : Stop} {tl : List (BitVec 64 × Nat)} {S : Nat} {rt : Runtime} (h : rtPreB R s S = true)
    (hinv : rt.Inv (s.σT R tl) s.data.dmem) : RtPre rt S (s.σT R tl) s.data := by
  simp only [rtPreB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hst⟩, hdis⟩, hmap⟩, hso⟩, hslot⟩, hgo⟩, hlg⟩, hpw⟩, hsg⟩ := h
  have hmap' := liveMapped_of (σ := s.σT R tl) hmap
  refine ⟨stack_of hst, hinv, ⟨?_, liveDisjoint_of (σ := s.σT R tl) hdis, hmap'⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro b hb i hi ho
    exact ho.1.2 ⟨b, hb, inRange_add (by have := (hmap' b hb).2.2.2.1; omega) hi⟩
  · intro p hp ho
    exact regionsApart_of hso p ⟨_, List.mem_singleton_self _, by rwa [scratchRet, Stop.rsp_data] at hp⟩ ho.1.1
  · intro l hl
    have := hslot l hl
    exact ⟨wordAt_of this.1, noWrap_of this.2, fun i hi ho ↦
      regionsApart_of hgo _ ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩ ho.1.1⟩
  · intro b hb l hl i hi hin
    exact regionsApart_of hlg _ ⟨b, hb, hin⟩ ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩
  · exact hpw.imp fun h ↦ apart_of h
  · intro l hl i hi hs
    exact regionsApart_of hsg _ ⟨_, List.mem_singleton_self _, by rwa [scratchRet, Stop.rsp_data] at hs⟩
      ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hi⟩

end

section
variable [Kraken.Labels]

theorem staticsReady_of {R : Rec} {s : Stop} {tl : List (BitVec 64 × Nat)} {S : Nat} {rs rl : List (BitVec 64 × Nat)} {P : BitVec 64 → Prop}
    (hP : ∀ p, P p → InRegions rl p) (h : staticsReadyB R s tl S rs rl = true) :
    StaticsReady S (s.σT R tl) rs P s.data := by
  simp only [staticsReadyB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun r hr ↦ ?_, h2.imp fun h ↦ apart_of h, fun r hr p hp ↦ ?_⟩
  · have := h1 r hr
    exact ⟨mappedAt_of this.1.1, noWrap_of this.1.2, gotApart_of this.2⟩
  · obtain ⟨ho, hl⟩ := h3 r hr
    have := ownedOffT_of ho p hp
    exact ⟨this.2, this.1, fun hq ↦ regionsApart_of hl p ⟨_, List.mem_singleton_self _, hp⟩ (hP p hq)⟩

theorem stdUsable_of {s : Stop} {tb : BitVec 64} (h : stdUsableB s tb = true) : StdUsable tb s.data.dmem := by
  simp only [stdUsableB, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨wordAt_of h1, ?_, wordAt_of h3, ?_, ?_⟩
  · rcases h2 with (h | h) | h
    · exact .inl (wordAt_of h)
    · exact .inr (.inl (wordAt_of h))
    · exact .inr (.inr (wordAt_of h))
  · rcases h4 with h | h
    · exact ⟨0, by omega, wordAt_of h⟩
    · exact ⟨1, by omega, wordAt_of h⟩
  · exact h5.imp wordAt_of wordAt_of

theorem onceVtable_of {R : Rec} {s : Stop} {tl : List (BitVec 64 × Nat)} {S : Nat} {vt cl : Label} {word : BitVec 64}
    (h : onceVtableB R s tl S vt cl word = true) : OnceVtable S (s.σT R tl) vt cl word s.data := by
  simp only [onceVtableB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨wordAt_of h1, noWrap_of h2, fun p hp ↦ ?_⟩
  have := ownedOffT_of h3 p hp
  refine ⟨this.2, this.1, fun hin ↦ ?_⟩
  have e := inRange_toNat (noWrap_of h2) hp
  have e' := inRange_toNat (noWrap_of h4) hin
  have := apart_of h5
  unfold Apart at this
  omega

end


end

end ProverX64V3Clmul.Runtime.RealRun
