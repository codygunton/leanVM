module

public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract

/-!
# `segments::run`'s representations where memory agrees (x86-64)

Each holds in `d'` where `d'` agrees with `d` on the bytes it reads (`SegWalk.AgreeAt`): a stream
(`StreamAt`, `40` bytes), the `Run` (`RunAt`: its `288` bytes, each stream's, each bytecode count's),
the prediction (`PredAt`: its `96` bytes, each cursor's and cursor step's) and its arguments
(`ArgsAt`: the `Vec`'s header, each element's `48` bytes), an output and its heap (`OutAt`, the
kit's `Heap`: the output's `584` bytes, its blocks, the kit's reads and read-only data). A cut's walk
that writes none of them (the frame's words, a block of its own) keeps them.
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.RawVec ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt wAgree wAgreeLit)
open ProverAsm.Model.Segments (Prediction Arg)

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

/-- **The prediction** where memory agrees on its `96` bytes, each cursor's and each cursor step's
`8`. -/
theorem PredAt.agree {A : Type} {a : BitVec 64} {hc hd : VecHdr} {p : Prediction A}
    (h : PredAt d a hc hd p) (ha : AgreeAt d d' a 96)
    (hcu : ∀ i < p.at2.cursors.length, AgreeAt d d' (hc.ptr + BitVec.ofNat 64 (8 * i)) 8)
    (hdc : ∀ i < p.dcur.length, AgreeAt d d' (hd.ptr + BitVec.ofNat 64 (8 * i)) 8) :
    PredAt d' a hc hd p :=
  ⟨SegWalk.VecHdrAt.agree h.cursors (ha.sub0 (by decide)),
    fun i hi ↦ wAgree (h.cursor i hi) (hcu i hi),
    wAgreeLit 24 h.fp ha (by decide), wAgreeLit 28 h.nextFree ha (by decide),
    SegWalk.VecHdrAt.agree h.dcurs (ha.sub (by decide)),
    fun i hi ↦ wAgree (h.dcur i hi) (hdc i hi),
    wAgreeLit 80 h.pc ha (by decide), wAgreeLit 84 h.stream ha (by decide),
    wAgreeLit 88 h.stride ha (by decide), wAgreeLit 92 h.dnf ha (by decide)⟩

/-- **The prediction's arguments** where memory agrees on the `Vec`'s header and each element's
`48` bytes. -/
theorem ArgsAt.agree {a : BitVec 64} {hh : VecHdr} {args : List Arg} (h : ArgsAt d a hh args)
    (ha : AgreeAt d d' a 24)
    (hel : ∀ i < args.length, AgreeAt d d' (hh.ptr + BitVec.ofNat 64 (48 * i)) 48) :
    ArgsAt d' a hh args := by
  have e : ∀ i o, hh.ptr + BitVec.ofNat 64 (48 * i + o) =
      hh.ptr + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 o := fun i o ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨SegWalk.VecHdrAt.agree h.hdr ha,
    fun i hi ↦ SegWalk.CellAt.agree (h.cell i hi) ((hel i hi).sub0 (by decide)),
    fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have h1 := h.off i hi
    rw [e] at h1 ⊢
    exact wAgreeLit 32 h1 (hel i hi) (by decide)
  · have h1 := h.ratio i hi
    rw [e] at h1 ⊢
    exact wAgreeLit 40 h1 (hel i hi) (by decide)

/-- **An output and its heap** where memory agrees on the output's `584` bytes, its blocks `bl`,
the kit's reads and read-only data (`WalkKit.out_frame`, `WalkKit.heap_move` in place). -/
theorem WalkKit.outHeap_agree {T : Type} (K : WalkKit T) {o : BitVec 64} {x : OutHdrs}
    {g : ProverAsm.Model.Segments.SegOut} {bl : List Region} (hO : OutAt d o x g)
    (hH : K.Heap d o (o + 288#64) (o + 560#64) g.1 g.2.1 g.2.2 bl)
    (hag : ∀ p, InRange o outBytes p ∨ InRegions bl p ∨ K.reads p ∨ InRegions K.ro p →
      d'.get? p = d.get? p) :
    OutAt d' o x g ∧ K.Heap d' o (o + 288#64) (o + 560#64) g.1 g.2.1 g.2.2 bl := by
  refine ⟨K.out_frame d d' o x g bl hH hO (fun p h ↦ hag p (by
      rcases h with h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))]))
    fun p h ↦ hag p (.inr (.inr (.inr h))), ?_⟩
  refine K.heap_move d d' o (o + 288#64) (o + 560#64) o (o + 288#64) (o + 560#64) g.1 g.2.1 g.2.2
    bl hH (fun i hi ↦ hag _ (.inl (ProverX64V3Clmul.Hints.inRange_off0 ?_)))
    (fun i hi ↦ hag _ (.inl (ProverX64V3Clmul.Hints.inRange_off ?_)))
    (fun i hi ↦ hag _ (.inl (ProverX64V3Clmul.Hints.inRange_off ?_)))
    (fun p h ↦ hag p (.inr (.inl h))) fun p h ↦ hag p (.inr (.inr (.inr h)))
  · unfold outBytes; unfold runBytes at hi; omega
  · unfold outBytes; unfold segBytes at hi; omega
  · unfold outBytes; omega

end

end ProverX64V3Clmul.Execute.SegRun
