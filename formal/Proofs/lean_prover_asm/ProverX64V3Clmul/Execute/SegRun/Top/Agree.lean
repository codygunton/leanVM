module

public import ProverX64V3Clmul.Execute.SegRun.Worker.ContractPart
public import ProverX64V3Clmul.Execute.SegWalk.Agree
public import ProverX64V3Clmul.Execute.WalkMem.Callee.HeldPart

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

/-- **The `Mem` held** where memory agrees on its footprint and `TABLE`'s memory, the runtime
unchanged (`MemHeld.frame`). -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.agree [Kraken.Labels] {σ : RtState}
    {ma : BitVec 64} {hm : WalkMem.MemHdrs} {x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow}
    {tb : Option ProverX64V3Clmul.Hints.GPowHdr} (H : WalkMem.MemHeld σ d ma hm x tb)
    (hag : ∀ p, WalkMem.memFoot ma hm x p ∨ ProverX64V3Clmul.Hints.TableMem tb p →
      d'.get? p = d.get? p) : WalkMem.MemHeld σ d' ma hm x tb :=
  H.frame hag (fun b hb ↦ (H.live b hb).1)
    (fun g hg b hb ↦ by
      obtain ⟨-, -, -, -, hw⟩ := H.table
      subst hg
      exact (hw.2.2.2.1 b hb).1)
    (fun b hb hn ↦ absurd hb hn) (G := fun _ ↦ False) (fun p hp ↦ .inl hp)
    (fun _ hg ↦ False.elim hg)

end

end ProverX64V3Clmul.Execute.SegRun
