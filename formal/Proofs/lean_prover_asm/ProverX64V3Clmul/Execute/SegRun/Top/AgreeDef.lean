module

public import ProverX64V3Clmul.Execute.SegRun.Worker.ContractJt
public import ProverX64V3Clmul.Execute.WalkMem.Callee.HeldDef

/-!
# Part of `Agree` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Agree`:
`agree`, `agree`, `agree`, `agree`.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt wAgree wAgreeLit)

public section

variable {d d' : DataMem}

/-- **A stream** where memory agrees on its `40` bytes. -/
theorem StreamAt.agree {a : BitVec 64} {e : BitVec 64 × Nat} {s : ProverAsm.Model.Execute.Stream}
    (h : StreamAt d a e s) (ha : AgreeAt d d' a 40) : StreamAt d' a e s :=
  ⟨wAgreeLit 16 h.entries ha (by decide), wAgreeLit 24 h.len ha (by decide), h.present, h.size,
    wAgreeLit 32 h.next ha (by decide)⟩

/-- **The `Run`** where memory agrees on its `288` bytes, each stream's `40` and each bytecode
count's `4`. -/
theorem RunAt.agree {a : BitVec 64} {hs : VecHdr} {es : Nat → BitVec 64 × Nat} {hc : VecHdr}
    {pcs : Nat} {r : ProverAsm.Model.Execute.Run} (h : RunAt d a hs es hc pcs r)
    (ha : AgreeAt d d' a 288)
    (hst : ∀ i < r.streams.size, AgreeAt d d' (hs.ptr + BitVec.ofNat 64 (40 * i)) 40)
    (hcn : ∀ i < pcs, AgreeAt d d' (hc.ptr + BitVec.ofNat 64 (4 * i)) 4) :
    RunAt d' a hs es hc pcs r :=
  ⟨wAgreeLit 272 h.pc ha (by decide), wAgreeLit 276 h.fp ha (by decide),
    wAgreeLit 280 h.nextFree ha (by decide), wAgreeLit 264 h.steps ha (by decide),
    SegWalk.VecHdrAt.agree h.streams (ha.sub0 (by decide)),
    fun i hi ↦ (h.stream i hi).agree (hst i hi),
    SegWalk.VecHdrAt.agree h.counts (ha.sub (by decide)),
    fun i hi ↦ wAgree (h.count i hi) (hcn i hi)⟩

/-- **A `Rows<_>`** where memory agrees on its `32` bytes and each chunk's `Vec` header. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.RowsAt.agree {a : BitVec 64}
    {h : WalkMem.RowsHdr} {n : Nat} (hr : WalkMem.RowsAt d a h n) (ha : AgreeAt d d' a 32)
    (hc : ∀ i < h.chunks.length, AgreeAt d d' (h.outer.ptr + BitVec.ofNat 64 (24 * i)) 24) :
    WalkMem.RowsAt d' a h n :=
  ⟨SegWalk.VecHdrAt.agree hr.1 (ha.sub0 (by decide)), wAgreeLit 24 hr.2.1 ha (by decide), hr.2.2.1,
    fun i hi ↦ ⟨(hr.2.2.2 i hi).1, SegWalk.VecHdrAt.agree (hr.2.2.2 i hi).2 (hc i hi)⟩⟩

/-- **The `RowSet`** where memory agrees on its `192` bytes and each chunk's `Vec` header. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.RowSetAt.agree {a : BitVec 64}
    {rh : List WalkMem.RowsHdr} (hr : WalkMem.RowSetAt d a rh) (ha : AgreeAt d d' a 192)
    (hc : ∀ j (hj : j < rh.length), ∀ i < (rh[j]'hj).chunks.length,
      AgreeAt d d' ((rh[j]'hj).outer.ptr + BitVec.ofNat 64 (24 * i)) 24) :
    WalkMem.RowSetAt d' a rh := by
  refine ⟨hr.1, fun j hj ↦ ?_⟩
  obtain ⟨n, hn⟩ := hr.2 j hj
  have h6 : j < 6 := hr.1 ▸ hj
  exact ⟨n, hn.agree (ha.sub (by omega)) (hc j hj)⟩

end

end ProverX64V3Clmul.Execute.SegRun
