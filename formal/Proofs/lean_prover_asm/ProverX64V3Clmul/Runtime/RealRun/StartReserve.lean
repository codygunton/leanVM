module

public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import ProverX64V3Clmul.Runtime.RealRun.Regions
public import ProverAsm.Contract.Prove.TranscriptInit
public import Bridge.ProverAsm.Statement.RawVec

/-!
# Checks of `ProverState::new`'s entry and of a `RawVecInner` at a stop

- `initPreB` (`initPre_of`): `InitPre S iv pi m` of `prove_execution`'s fragment at `.LBB325_466`, the IV and the public input read off
  the memory (`ivOf`: the four words at `184(%rbp)`; `piOf`: the words `0, 1, 3, 4` at `(%r9)`, as `piWords` lays them out). The
  check compares the bytes with the ones `digestBytes` and `piBytes` give, so the two zero limbs of the public input are checked.
- `rawVecAtB` (`rawVecAt_of`): `RawVecAt d a h` for the header `hdrOf` reads at `a` (capacity at `a`, pointer at `a + 8`). `BlocksLive`
  of its block is `blocksLiveB` (`blocksLive_of`), `Disjoint` of `(a, 16) :: stackRegion m S :: h.block 1` is `disjointB`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Contract.Transcript (InitPre piBytes ivAddr initReads)
open ProverAsm.Statement
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Statement.Transcript (digestSize)
open ProverAsm.Statement.RawVec (RawVecAt)

@[expose] public section

/-- The program's Fiat-Shamir IV: the four words at `184(%rbp)`. -/
def ivOf (s : Stop) : Digest256 :=
  let a := s.reg .rbp + 184#64
  #v[wordOf s a 0, wordOf s a 1, wordOf s a 2, wordOf s a 3]

/-- The public input: the words `0, 1, 3, 4` at `(%r9)` (the words `2` and `5` are the zero limbs `piBytes` checks). -/
def piOf (s : Stop) : Digest256 :=
  let a := s.reg .r9
  #v[wordOf s a 0, wordOf s a 1, wordOf s a 3, wordOf s a 4]

/-- **`InitPre S iv pi m` at the stop**, `iv` and `pi` as `ivOf` and `piOf` read them. -/
def initPreB [Kraken.Labels] (s : Stop) (S : Nat) : Bool :=
  let rs : List (BitVec 64 × Nat) := [(TranscriptTier.rcAddr, TranscriptTier.rcSize), (s.reg .rbp + 184#64, digestSize), (s.reg .r9, 48)]
  dfB s && decide ((s.reg .rsp).toNat % 16 = 0) && stackB s S && noWrapB (s.reg .rsp) 2888 &&
    mappedAtB s (s.reg .rsp) 2888 && rcAtB s && bytesB s (s.reg .rbp + 184#64) (digestBytes (ivOf s)) &&
    bytesB s (s.reg .r9) (piBytes (piOf s)) && rs.all (fun r ↦ noWrapB r.1 r.2) &&
    rs.all fun r ↦ apartB r.1 r.2 (s.reg .rsp - BitVec.ofNat 64 S) (S + 2888)

/-- The header of the `RawVecInner` at `a` as the words hold it, `RawVecAt d a h` at the stop. -/
def rawVecAtB (s : Stop) (a : BitVec 64) (h : VecHdr) : Bool :=
  wordAtB s a 8 h.cap.toNat && wordAtB s (a + 8#64) 8 h.ptr.toNat

end

public section

/-- **`initPreB` gives `InitPre`**, of the IV and the public input `ivOf` and `piOf` read. -/
theorem initPre_of [Kraken.Labels] {s : Stop} {S : Nat} (h : initPreB s S = true) :
    InitPre S (ivOf s) (piOf s) s.data := by
  simp only [initPreB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdf, hal⟩, hst⟩, hnw⟩, hmap⟩, hrc⟩, hiv⟩, hpi⟩, hrn⟩, hra⟩ := h
  have e : initReads s.data = [(TranscriptTier.rcAddr, TranscriptTier.rcSize), (s.reg .rbp + 184#64, digestSize), (s.reg .r9, 48)] := by
    simp [initReads, ivAddr, Stop.reg_data]
  refine ⟨df_of hdf, by rw [Stop.rsp_data]; exact hal, stack_of hst, by rw [Stop.rsp_data]; exact noWrap_of hnw,
    by rw [Stop.rsp_data]; exact mappedAt_of hmap, rcAt_of hrc, ?_, ?_, ?_, ?_⟩
  · simpa [ivAddr, Stop.reg_data] using bytes_of hiv
  · simpa [Stop.reg_data] using bytes_of hpi
  · rw [e]; intro r hr; exact noWrap_of (hrn r hr)
  · rw [e, Stop.rsp_data]; intro r hr; exact apart_of (hra r hr)

/-- **`rawVecAtB` gives `RawVecAt`.** -/
theorem rawVecAt_of {s : Stop} {a : BitVec 64} {h : VecHdr} (hc : rawVecAtB s a h = true) : RawVecAt s.data.dmem a h := by
  simp only [rawVecAtB, Bool.and_eq_true] at hc
  exact ⟨wordAt_of hc.1, wordAt_of hc.2⟩

end

end ProverX64V3Clmul.Runtime.RealRun
