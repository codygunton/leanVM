module

public import ProverAsm.Contract.Prove.TopoIf
public import ProverAsm.Contract.Prove.TablesKept
public import ProverAsm.Contract.Prove.ExecuteOnceShared
import ProverAsm.Contract.Prove.ReadyVocab
import ProverAsm.Heavy

/-!
# Which pool the shared memory has (x86-64)

`readyVocab` says that a pool is ready, or that there is none. It does not say which pool. Here is one more fact of the shared memory, on `POOL`'s 16 bytes only:

- **`PoolOf W d`**: if `POOL` is set up in `d` (if there is a pool), the address of the pool in it is in `W`. With no pool this holds for each `W`. So a contract whose entry has no pool can carry it, and at its end it says which pool there is. `PoolOf.ready`: so each pool that is ready in `d`, with two threads or more, is in `W`;
- `HasPool V`: the shared memory of `V` has `POOL`'s bytes; `readyVocab_pool`: the pinned prover's has them, and so have its other forms;
- **`ExecVocab.pooled`**: the shared memory of `V` with `PoolOf W`; `SharedStep.pooled`, `ExecuteOncePre.pooled`, `ExecuteOncePost.pooled`: the contracts take the fact at their end from the state there; `.unpooled`: without it.

**Not said**: which set `W` is. With `W` = every address the fact says nothing. The set that is meant is `PoolSet` of an execution (`Runtime/PoolSet`); the address of the pool's workers, a word in the pool; that a setup of `POOL` gives an address in `W`: the place of the setup must show it.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.End
open ProverAsm.Statement.Commit.X64 (PoolReady Scratches)

@[expose] public section

/-- A byte of `POOL`: the pool's address and the `Once`. -/
abbrev InPool [Kraken.Labels] (q : BitVec 64) : Prop := InRange (addrOf poolLabel) 16 q

/-- **If `POOL` is set up in `d`, the pool's address is in `W`.** -/
def PoolOf [Kraken.Labels] (W : BitVec 64 → Prop) (d : DataMem) : Prop :=
  ∀ a : BitVec 64, ProverAsm.Runtime.WordAt d (addrOf poolLabel) 8 a.toNat → ProverAsm.Runtime.WordAt d (addrOf poolLabel + 8#64) 4 0 → W a

/-- **The shared memory of `V` has `POOL`'s bytes.** -/
def HasPool [Kraken.Labels] (V : ExecVocab) : Prop := ∀ {σ : RtState} {d : DataMem} {H : BitVec 64 → Prop}, V.Sh.At σ d H → ∀ q, InPool q → H q

end

public section

/-- `PoolOf` speaks of `POOL`'s bytes only. -/
theorem PoolOf.step [Kraken.Labels] {W : BitVec 64 → Prop} {d d' : DataMem} (h : PoolOf W d) (hs : ∀ q, InPool q → d'.get? q = d.get? q) : PoolOf W d' := fun a h1 h2 ↦
  h a (h1.of_agree fun i hi ↦ (hs _ (inRange_add (by omega))).symm) (h2.of_agree fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (hs _ (inRange_add (show 8 + i < 16 by omega))).symm)

end

@[expose] public section

/-- **The shared memory of `V`, where the pool is in `W`.** -/
def ExecVocab.pooled [Kraken.Labels] (V : ExecVocab) (hV : HasPool V) (W : BitVec 64 → Prop) : ExecVocab where
  Sh :=
    { At := fun σ d H ↦ V.Sh.At σ d H ∧ PoolOf W d
      off := fun h ↦ V.Sh.off h.1
      step := fun h h1 h2 h3 h4 h5 h6 ↦ ⟨V.Sh.step h.1 h1 h2 h3 h4 h5 h6, h.2.step fun q hq ↦ h3 q (hV h.1 q hq)⟩ }
  writes := V.writes
  frees := V.frees
  topology h := V.topology h.1
  writes_held h := V.writes_held h.1
  frees_held h := V.frees_held h.1
  congr h := V.congr h.1

end

public section

variable [Kraken.Labels] {V : ExecVocab} {W : BitVec 64 → Prop} {hV : HasPool V} {σ σ' : RtState} {d d' : DataMem} {H H' : BitVec 64 → Prop}

/-- With no pool. -/
theorem PoolOf.of_uninit (h : PoolUninit d) : PoolOf W d := fun _ _ h0 ↦ absurd (h0.2.symm.trans h.2) (by decide)

/-- **Each pool that is ready in `d`, with two threads or more, is in `W`.** -/
theorem PoolOf.ready {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} (h : PoolOf W d) (hr : PoolReady σ T p wp cell sc d) (hT : 2 ≤ T) : W p :=
  have hp := (hr.1.2.1 hT).pool
  h p hp.1 hp.2.1

/-- With a ready pool in `W`. -/
theorem PoolOf.of_ready {T : Nat} {p wp cell : BitVec 64} {sc : Scratches} (hr : PoolReady σ T p wp cell sc d) (hT : 2 ≤ T) (hW : W p) : PoolOf W d := fun _ h _ ↦
  BitVec.eq_of_toNat_eq (h.2.symm.trans (hr.1.2.1 hT).pool.1.2) ▸ hW

/-- **The pinned prover's shared memory has `POOL`.** -/
theorem readyVocab_pool {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} : HasPool (readyVocab tb cell off σs ms) := fun h q hq ↦ by
  obtain ⟨_, _, -, hH⟩ := vocab_iff.1 h
  exact (hH q).2 (.inl (.inr (stat_ready (l := (poolLabel, 16)) (by decide +kernel) hq)))

theorem HasPool.whole (h : HasPool V) : HasPool V.whole := fun h0 ↦ h h0

theorem HasPool.tabled {w : DataMem} (h : HasPool V) : HasPool (V.tabled w) := fun h0 ↦ h h0.1

theorem HasPool.topoIf {b : Bool} (h : HasPool V) : HasPool (V.topoIf b) := fun h0 ↦ h (ExecVocab.topoIf_base h0)

section
variable {rt : Runtime} {S : Nat} {m m' m0 : MachineData} {Wr : BitVec 64 → Prop} {Fd : HeapBlock → Prop}

theorem SharedStep.pooled (h : SharedStep V rt S σ σ' H H' Wr Fd m m') (hp : PoolOf W m'.dmem) : SharedStep (V.pooled hV W) rt S σ σ' H H' Wr Fd m m' :=
  ⟨h.post, h.own, h.live, h.keeps, h.df, h.hole, ⟨h.state, hp⟩, h.grow, h.next, h.nextFrees⟩

theorem SharedStep.unpooled (h : SharedStep (V.pooled hV W) rt S σ σ' H H' Wr Fd m m') : SharedStep V rt S σ σ' H H' Wr Fd m m' ∧ PoolOf W m'.dmem :=
  ⟨⟨h.post, h.own, h.live, h.keeps, h.df, h.hole, h.state.1, h.grow, h.next, h.nextFrees⟩, h.state.2⟩

theorem ExecuteOncePre.pooled {Z : BitVec 64 → Prop} {σ0 : RtState} {PR : ProgramRepr} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} (h : ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg m)
    (hp : PoolOf W m.dmem) : ExecuteOncePre (V.pooled hV W) Z σ0 m0 PR rt S σ H x program bl seg m :=
  { h with shared := ⟨⟨h.shared.1, hp⟩, h.shared.2⟩ }

theorem ExecuteOncePre.unpooled {Z : BitVec 64 → Prop} {σ0 : RtState} {PR : ProgramRepr} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} (h : ExecuteOncePre (V.pooled hV W) Z σ0 m0 PR rt S σ H x program bl seg m) :
    ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg m ∧ PoolOf W m.dmem :=
  ⟨{ h with shared := ⟨h.shared.1.1, h.shared.2⟩ }, h.shared.1.2⟩

/-- The fact names no new block that can be freed. -/
theorem ExecVocab.pooled_frees {b : Bool} : ((V.pooled hV W).topoIf b).frees = (V.topoIf b).frees := by
  cases b <;> rfl

/-- The two facts together, in the other order. -/
theorem SharedStep.pooled_topoIf {b : Bool} (h : SharedStep (V.topoIf b) rt S σ σ' H H' Wr Fd m m') (hp : PoolOf W m'.dmem) : SharedStep ((V.pooled hV W).topoIf b) rt S σ σ' H H' Wr Fd m m' := by
  cases b with
  | false => exact SharedStep.pooled (V := V) (hV := hV) h hp
  | true => exact ⟨h.post, h.own, h.live, h.keeps, h.df, h.hole, ⟨⟨h.state.1, hp⟩, h.state.2⟩, h.grow, h.next, h.nextFrees⟩

theorem ExecuteOncePre.unpooled_topoIf {b : Bool} {Z : BitVec 64 → Prop} {σ0 : RtState} {PR : ProgramRepr} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}
    (h : ExecuteOncePre ((V.pooled hV W).topoIf b) Z σ0 m0 PR rt S σ H x program bl seg m) : ExecuteOncePre (V.topoIf b) Z σ0 m0 PR rt S σ H x program bl seg m ∧ PoolOf W m.dmem := by
  cases b with
  | false => exact ExecuteOncePre.unpooled (V := V) (hV := hV) h
  | true => exact ⟨{ h with shared := ⟨⟨h.shared.1.1.1, h.shared.1.2⟩, h.shared.2⟩ }, h.shared.1.1.2⟩

variable {Trace Block : Type} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {program : ProverAsm.Model.Shim.Program} {seg : Bool}

theorem ExecuteOncePost.pooled (h : ExecuteOncePost V R XR rt S σ H program seg m m') (hp : PoolOf W m'.dmem) : ExecuteOncePost (V.pooled hV W) R XR rt S σ H program seg m m' :=
  let ⟨σ', H', h1, h2⟩ := h
  ⟨σ', H', h1.pooled hp, h2⟩

theorem ExecuteOncePost.unpooled (h : ExecuteOncePost (V.pooled hV W) R XR rt S σ H program seg m m') : ExecuteOncePost V R XR rt S σ H program seg m m' ∧ PoolOf W m'.dmem :=
  let ⟨σ', H', h1, h2⟩ := h
  ⟨⟨σ', H', h1.unpooled.1, h2⟩, h1.unpooled.2⟩

end

end

#guard_axioms readyVocab_pool
#guard_axioms SharedStep.pooled_topoIf
#guard_axioms ExecuteOncePost.unpooled

end ProverAsm.Contract.Prove.EntryImage
