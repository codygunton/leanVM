module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Push

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `TailOk`

The tail from the bumps (`5262`) to the back edge (`5720`): `tail_bumps`, then the push of the
`Drow`, into the last chunk (`push_inChunk`, from `5330`) or into a new one (`NewChunkOk`, from
`5309`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (emitOf)

@[expose] public section

variable [Host]

/-- **The push into a new chunk** (`5309`): the `Drow` table's `n` rows a multiple of `CHUNK`, the
loop after the bumps (`Bumped`); the back edge `5720` (`TailPost`) or a stop. -/
def NewChunkOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L m0 (s s' : LS) a2 a3 m n o1 o2 o3 mode,
    c.K = K → c.rt = rt → c.S = S → On c s0 L m0 →
    Bumped c s0 L m0 (ProverAsm.Model.Execute.derefBumps s.mem a2 a3) s' m →
    RowsAt m.dmem (c.slot 1584) (tableHdr s0.rh 3) n → n % chunkRows = 0 →
    OpIns (.deref o1 o2 o3 mode) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc) →
    Eventually (step1 Host.exe) (fun st ↦
      TailPost c k s0 L m0 (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) a2 a3 s st ∨
        AtStop st) ⟨m, Host.addrOf (k + 5309)⟩

/-- **The tail**: the bumps, then the push into the last chunk or a new one. -/
theorem tailOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hg : MemGrowSpec rt S)
    (hnew : NewChunkOk K rt S) : TailOk K rt S := by
  intro k hpl c s0 L o1 o2 o3 mode m0 a2 a3 s m hK hrt hS h0 h _ _ hins hcnt
  subst hrt hS
  refine tail_bumps hpl hg h0 h ⟨hcnt.1, counts_room hcnt.2.1 hcnt.2.2⟩
    (fun st h ↦ .done _ (.inr h)) fun st n hrows hpc s' hb ↦ ?_
  rcases hpc with ⟨hpc, hz⟩ | ⟨hpc, hz, h13, hbx⟩
  · rw [state_eta hpc]
    exact hnew k hpl c s0 L m0 s s' a2 a3 st.data n o1 o2 o3 mode hK rfl rfl h0 hb hrows hz hins
  · rw [state_eta hpc]
    exact push_inChunk hpl h0 hb hrows hz h13 hbx hins

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
