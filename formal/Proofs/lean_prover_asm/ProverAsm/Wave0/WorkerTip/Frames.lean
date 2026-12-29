import ProverAsm.Contract.Prove.ReadyState

/-!
# `WORKER_ID` stays 0 (untrusted)

At the first entry the word is 0 (`FirstState.worker`, a premise on the process). From there every state that the proofs of
the image give keeps it: the setup of the pool, each dispatch, each return, and the caller's code between two calls.
-/

namespace Wave0.WorkerId

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.EntryImage

section
variable [Kraken.Labels] {I : Image} {rt : Runtime} {σ σ' : RtState} {tb cell pool wp : BitVec 64} {off n unit T S : Nat}
  {R M : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {m m' : MachineData} {d d' : DataMem} {sc : Scratches}

/-- At the first call of the process. -/
theorem of_loaded (h : LoadedImage I σ tb off n unit R buf cap m) :
    WordAt m.dmem (tb + addrOf workerIdDtpoffLabel) 8 0 := h.first.worker

/-- In a pool that is ready for a dispatch. -/
theorem of_poolReady (h : PoolReady σ T pool wp cell sc d) : WordAt d cell 8 0 := h.1.2.2.1

/-- In the statics' state between two calls, with the pool set up or not. -/
theorem of_ready (h : ReadyState σ tb cell off M d) : WordAt d cell 8 0 := by
  rcases h.pool with h | ⟨_, _, _, _, -, -, h, -⟩
  · exact h.worker
  · exact of_poolReady h

/-- **After each dispatch**, from what its contract gives back. -/
theorem of_dispatch {freed : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat}
    (h : DispatchRt rt σ σ' pool wp cell T sc freed lines' m m') : WordAt m'.dmem cell 8 0 := of_poolReady h.2.2.1

/-- **At an entry**, on both arms of `P04Entry`: the first call, or a later one. -/
theorem at_entry (hc : cell = tb + addrOf workerIdDtpoffLabel)
    (h : LoadedImage I σ tb off n unit R buf cap m ∨ ReadyState σ tb cell off M m.dmem) : WordAt m.dmem cell 8 0 :=
  h.elim (fun h => hc ▸ of_loaded h) of_ready

end

/-- **At the next call**: the caller's own code between two calls leaves the bytes that the statics hold. -/
theorem next [Host] {I : Image} {rt : Runtime} {σ : RtState} {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop}
    {m : MachineData} {d : DataMem} (h : LeftReady I rt σ tb cell off M m)
    (hk : ∀ p, ProverAsm.Contract.Prove.EntryImage.Held I σ tb M p → d.get? p = m.dmem.get? p) :
    WordAt d cell 8 0 :=
  (of_ready h.ready).of_agree fun _ hi =>
    hk _ (.inr (.inl (h.ready.thread _ (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))))

/-- **A step of any code that leaves the word's 8 bytes** (`W`: what it may write). -/
theorem of_frame {d d' : DataMem} {cell : BitVec 64} {W : BitVec 64 → Prop} (h : WordAt d cell 8 0)
    (hs : SameOutside d d' W) (hW : ∀ p, InRange cell 8 p → ¬ W p) : WordAt d' cell 8 0 :=
  h.of_agree fun _ hi => hs _ (hW _ (ProverAsm.Runtime.inRange_add hi))

end Wave0.WorkerId
