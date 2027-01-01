module

public import Elf.X64.Sym.Cfg.RtPost
public import Bridge.ProverAsm.Statement.Runtime
public import Elf.X64.Sym.Bytes
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# The runtime's contracts at a larger stack budget

A contract at the stack budget `S` assumes that the callee uses at most `S` bytes below its RSP. Most
contracts hold at every larger budget `S'` once they hold at `S`: their precondition asks for more
stack (`RtPre`, `StackOk` and the caller's objects off the larger scratch stack), and their
postcondition allows more writes below RSP (`RtPost`, `UpToScratch`). A byte the runtime hands out was
its own or unmapped at the call, so it is off the larger scratch stack too, which `RtPre` keeps from the
runtime's memory and `StackOk` maps (`not_scratchRet_of_fresh`).

`contracts_up` gives the seventeen such contracts of `Contracts` at `S'` from `Contracts` at `S`.
`drain`'s and `Once::call`'s contracts are not of this kind: their budget is also the stack of the job
or of the closure they run, which their hypotheses quantify over. `RuntimeContracts` states them at
each budget they hold at, and `RuntimeContracts.contracts` gives the whole of `Contracts` at every
budget from `S` to the workers' `Sw`: the per-depth budgets of the prover's call sites come from the one
budget the end statements name.

The stack lemmas `scratch_mono`, `scratch_mono'` and `StackOk.down` are here for every proof that
changes a budget.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-! ## The stack -/

theorem scratch_mono {m : MachineData} {S S' : Nat} (hs : StackOk m S') (hle : S ≤ S') {p : BitVec 64}
    (h : scratchRet m S p) : scratchRet m S' p := by
  obtain ⟨h1, h2, -⟩ := hs
  unfold scratchRet InRange at h ⊢
  have e : p - (rspOf m - BitVec.ofNat 64 S') =
      (p - (rspOf m - BitVec.ofNat 64 S)) + BitVec.ofNat 64 (S' - S) := by
    bv_omega
  rw [e, toNat_add_ofNat _ _ (by omega)]
  omega

theorem scratch_mono' {m : MachineData} {S S' : Nat} (hs : StackOk m S') (hle : S ≤ S') {p : BitVec 64}
    (h : scratch m S p) : scratch m S' p := by
  obtain ⟨h1, h2, -⟩ := hs
  unfold scratch InRange at h ⊢
  have e : p - (rspOf m - BitVec.ofNat 64 S') =
      (p - (rspOf m - BitVec.ofNat 64 S)) + BitVec.ofNat 64 (S' - S) := by
    bv_omega
  rw [e, toNat_add_ofNat _ _ (by omega)]
  omega

theorem StackOk.down {m : MachineData} {S S' : Nat} (hs : StackOk m S') (hle : S ≤ S') :
    StackOk m S := by
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨by omega, h2, fun i hi => ?_⟩
  have := h3 (S' - S + i) (by omega)
  rwa [show rspOf m - BitVec.ofNat 64 S' + BitVec.ofNat 64 (S' - S + i) =
    rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i by bv_omega] at this

/-- A parker word is at a multiple of 4, where its thread's block is at a multiple of 8. -/
theorem parker_aligned {d : DataMem} {wp : BitVec 64} {i : Nat} (h : (threadOf d wp i).toNat % 8 = 0) :
    (parkerOf d wp i).toNat % 4 = 0 := by
  rw [show parkerOf d wp i = threadOf d wp i + BitVec.ofNat 64 threadParker from rfl, BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold threadParker
  omega

/-- A byte of the scratch stack and the return address is data memory. -/
theorem mapped_of_scratchRet {m : MachineData} {S : Nat} (hs : StackOk m S) {p : BitVec 64}
    (h : scratchRet m S p) : (m.dmem.get? p).isSome := by
  obtain ⟨-, -, h3⟩ := hs
  unfold scratchRet InRange at h
  have := h3 _ h
  rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (p - (rspOf m - BitVec.ofNat 64 S)).toNat = p
    by bv_omega] at this

/-- A byte of `n` bytes from `a` is `a` plus an offset below `n`. -/
theorem InRange.offset {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ i < n, a + BitVec.ofNat 64 i = p :=
  ⟨(p - a).toNat, h, by bv_omega⟩

/-- Widening the region a change of memory is confined to. -/
theorem SameOutside.mono {d d' : DataMem} {R R' : BitVec 64 → Prop} (h : SameOutside d d' R)
    (hR : ∀ p, R p → R' p) : SameOutside d d' R' :=
  fun p hp => h p fun hr => hp (hR p hr)

theorem UpToScratch.up {S S' : Nat} {Q : MachineData → MachineData → Prop} {m m' : MachineData}
    (hs : StackOk m S') (hle : S ≤ S') (h : UpToScratch S Q m m') : UpToScratch S' Q m m' :=
  let ⟨⟨d, hq, hso⟩, hk⟩ := h
  ⟨⟨d, hq, SameOutside.mono hso fun _ => scratch_mono' hs hle⟩, hk⟩

/-! ## The runtime's frame -/

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ σ' : RtState} {m m' : MachineData}

theorem RtPre.down (hle : S ≤ S') (h : RtPre rt S' σ m) : RtPre rt S σ m :=
  let ⟨hs, hi, hl, ho, hg, hgo⟩ := h
  ⟨StackOk.down hs hle, hi, hl, fun p hp => ho p (scratch_mono hs hle hp), hg,
    fun l hl i hi hsr => hgo l hl i hi (scratch_mono hs hle hsr)⟩

theorem RtPostRel.up {G Rel : BitVec 64 → Prop} (hs : StackOk m S') (hle : S ≤ S')
    (h : RtPostRel rt S σ σ' G Rel m m') : RtPostRel rt S' σ σ' G Rel m m' :=
  let ⟨hsv, hi, hl, hso, ho, hg⟩ := h
  ⟨hsv, hi, hl, SameOutside.mono hso fun _ hp => hp.imp_right (Or.imp_left (scratch_mono' hs hle)), ho, hg⟩

theorem RtPost.up {G : BitVec 64 → Prop} (hs : StackOk m S') (hle : S ≤ S')
    (h : RtPost rt S σ σ' G m m') : RtPost rt S' σ σ' G m m' :=
  RtPostRel.up hs hle h

/-- **A byte the runtime hands out is off the scratch stack**: it was the runtime's or unmapped at
the call, and the scratch stack and the return address are neither (`RtPre`). -/
theorem not_scratchRet_of_fresh (hpre : RtPre rt S σ m) {q : BitVec 64}
    (hq : σ.own q ∨ (m.dmem.get? q).isNone) : ¬ scratchRet m S q := fun hs => by
  rcases hq with hq | hq
  · exact hpre.2.2.2.1 q hs hq
  · have h1 := mapped_of_scratchRet hpre.1 hs
    rw [Option.isNone_iff_eq_none] at hq
    rw [hq] at h1
    exact absurd h1 (by simp)

theorem Handed.up {G : BitVec 64 → Prop} {p : BitVec 64} {n : Nat} (hpre : RtPre rt S' σ m)
    (hG : ∀ q, G q → ¬ scratchRet m S' q) (h : Handed S σ σ' G m m' p n) :
    Handed S' σ σ' G m m' p n :=
  let ⟨hmap, hnw, hb⟩ := h
  ⟨hmap, hnw, fun i hi =>
    let ⟨ha, ho, _⟩ := hb i hi
    ⟨ha, ho, by
      rcases ha with ha | ha | ha
      · exact not_scratchRet_of_fresh hpre (.inl ha)
      · exact not_scratchRet_of_fresh hpre (.inr ha)
      · exact hG _ ha⟩⟩

theorem Allocated.up {p : BitVec 64} {n : Nat} {al : BitVec 64 → Prop} {why : Prop} (hpre : RtPre rt S' σ m)
    (hle : S ≤ S') (h : Allocated rt S σ σ' m m' p n al why) : Allocated rt S' σ σ' m m' p n al why :=
  ⟨RtPost.up hpre.1 hle h.1,
    h.2.1.imp id fun ⟨a, b, c, d⟩ => ⟨a, Handed.up hpre (fun _ h => h.elim) b, c, d⟩, h.2.2⟩

end

/-! ## The contracts -/

section
variable [Host] {rt : Runtime} {S S' : Nat}

theorem Spec.weaken {e : Int64} {P P' : MachineData → Prop} {Q Q' : MachineData → MachineData → Prop}
    (h : Spec e P Q) (hP : ∀ m, P' m → P m) (hQ : ∀ m m', P' m → Q m m' → Q' m m') : Spec e P' Q' :=
  fun m hm => Eventually.mono (h m (hP m hm)) fun _ ⟨a, b, c⟩ => ⟨a, b, hQ _ _ hm c⟩

theorem SpecOrStop.weaken {e : Int64} {P P' : MachineData → Prop}
    {Q Q' : MachineData → MachineData → Prop} (h : SpecOrStop e P Q) (hP : ∀ m, P' m → P m)
    (hQ : ∀ m m', P' m → Q m m' → Q' m m') : SpecOrStop e P' Q' :=
  fun m hm => Eventually.mono (h m (hP m hm)) fun _ hs => hs.imp_left fun ⟨a, b, c⟩ => ⟨a, b, hQ _ _ hm c⟩

theorem MemcpySpec.up (h : MemcpySpec rt S) (hle : S ≤ S') : MemcpySpec rt S' :=
  Spec.weaken h (fun _ ⟨a, b, c⟩ => ⟨a, StackOk.down b hle, c.mono fun _ h => h.imp_right (scratch_mono b hle)⟩)
    fun _ _ hm ⟨u, d⟩ => ⟨UpToScratch.up hm.2.1 hle u, d⟩

theorem MemsetSpec.up (h : MemsetSpec rt S) (hle : S ≤ S') : MemsetSpec rt S' :=
  Spec.weaken h (fun _ ⟨a, b, c⟩ => ⟨a, StackOk.down b hle, c.mono fun _ h => h.imp_right (scratch_mono b hle)⟩)
    fun _ _ hm ⟨u, d⟩ => ⟨UpToScratch.up hm.2.1 hle u, d⟩

theorem MemmoveSpec.up (h : MemmoveSpec rt S) (hle : S ≤ S') : MemmoveSpec rt S' :=
  Spec.weaken h (fun _ ⟨⟨a, r⟩, d⟩ => ⟨⟨StackOk.down a hle, r⟩, d.mono fun _ h => h.imp_right (scratch_mono a hle)⟩)
    fun _ _ hm ⟨u, d⟩ => ⟨UpToScratch.up hm.1.1 hle u, d⟩

theorem BcmpSpec.up (h : BcmpSpec S) (hle : S ≤ S') : BcmpSpec S' :=
  Spec.weaken h (fun _ ⟨⟨a, r⟩, d⟩ => ⟨⟨StackOk.down a hle, r⟩, d⟩)
    fun _ _ hm ⟨e, so, sv⟩ => ⟨e, SameOutside.mono so fun _ => scratch_mono' hm.1.1 hle, sv⟩

theorem FutexWakeSpec.up (h : FutexWakeSpec S) (hle : S ≤ S') : FutexWakeSpec S' :=
  Spec.weaken h (fun _ ⟨⟨a, r⟩, d⟩ => ⟨⟨StackOk.down a hle, r⟩, d⟩)
    fun _ _ hm ⟨⟨so, sv⟩, d⟩ => ⟨⟨SameOutside.mono so fun _ => scratch_mono' hm.1.1 hle, sv⟩, d⟩

theorem Log10Spec.up (h : Log10Spec rt S) (hle : S ≤ S') : Log10Spec rt S' :=
  Spec.weaken h (fun _ ⟨a, hc, h0, h1, hd⟩ => ⟨StackOk.down a hle, hc, h0, h1, fun p b hp =>
      ⟨(hd p b hp).1, fun hs => (hd p b hp).2 (scratch_mono a hle hs)⟩⟩)
    fun _ _ hm ⟨so, sv⟩ => ⟨SameOutside.mono so fun _ => scratch_mono' hm.1 hle, sv⟩

/-- `log10`'s contract for a runtime `rt'` whose states are states of `rt`, with the same bytes or more. -/
theorem Log10Spec.of_inv {rt' : Runtime} (hi : ∀ σ d, rt'.Inv σ d → ∃ σ0, rt.Inv σ0 d ∧ ∀ q, σ0.own q → σ.own q)
    (h : Log10Spec rt S) : Log10Spec rt' S :=
  Spec.weaken h (fun _ ⟨a, hc, h0, h1, hd⟩ => ⟨a, hc, h0, h1, fun p b hp => hd p b fun σ d hσ =>
    let ⟨σ0, h2, h3⟩ := hi σ d hσ
    ⟨h3 p (hp σ0 d h2).1, (hp σ0 d h2).2⟩⟩) fun _ _ _ h => h

section
variable {rt' : Runtime} (hi : ∀ σ d, rt'.Inv σ d → ∃ r d1, rt.Inv r d1 ∧ ∀ q, r.own q → σ.own q ∧ d.get? q = d1.get? q)
include hi

/-- `memcpy`'s contract for a runtime that has the fixed bytes of `rt`. -/
theorem MemcpySpec.of_inv (h : MemcpySpec rt S) : MemcpySpec rt' S :=
  Spec.weaken h (fun _ ⟨a, b, c⟩ => ⟨a, b, c.weaken fun _ _ => .of_inv hi⟩) fun _ _ _ h => h

/-- `memmove`'s. -/
theorem MemmoveSpec.of_inv (h : MemmoveSpec rt S) : MemmoveSpec rt' S :=
  Spec.weaken h (fun _ ⟨a, c⟩ => ⟨a, c.weaken fun _ _ => .of_inv hi⟩) fun _ _ _ h => h

/-- `memset`'s. -/
theorem MemsetSpec.of_inv (h : MemsetSpec rt S) : MemsetSpec rt' S :=
  Spec.weaken h (fun _ ⟨a, b, c⟩ => ⟨a, b, c.weaken fun _ _ => .of_inv hi⟩) fun _ _ _ h => h

end

theorem TlsGetAddrSpec.up {tb : BitVec 64} (h : TlsGetAddrSpec rt S tb) (hle : S ≤ S') :
    TlsGetAddrSpec rt S' tb := fun σ =>
  Spec.weaken (h σ) (fun _ ⟨a, r⟩ => ⟨RtPre.down hle a, r⟩)
    fun _ _ hm ⟨⟨σ', p, l, x⟩, d⟩ => ⟨⟨σ', RtPost.up hm.1.1 hle p, l, x⟩, d⟩

theorem CxaThreadAtexitSpec.up (h : CxaThreadAtexitSpec rt S) (hle : S ≤ S') :
    CxaThreadAtexitSpec rt S' := fun σ m hm hc hd =>
  (h σ m (RtPre.down hle hm) hc hd).mono fun _ => .imp_left
    fun ⟨a, b, ⟨σ', p, l⟩, d⟩ => ⟨a, b, ⟨σ', RtPost.up hm.1 hle p, l⟩, d⟩

theorem CxaReturnsSpec.up (h : CxaReturnsSpec rt S) (hle : S ≤ S') : CxaReturnsSpec rt S' := fun σ =>
  Spec.weaken (h σ) (fun _ ⟨a, r⟩ => ⟨RtPre.down hle a, r⟩)
    fun _ _ hm ⟨⟨⟨σ', p, l⟩, e⟩, d⟩ => ⟨⟨⟨σ', RtPost.up hm.1.1 hle p, l⟩, e⟩, d⟩

theorem MallocSpec.up (h : MallocSpec rt S) (hle : S ≤ S') : MallocSpec rt S' := fun σ =>
  Spec.weaken (h σ) (fun _ ⟨a, r⟩ => ⟨RtPre.down hle a, r⟩)
    fun _ _ hm ⟨⟨σ', al⟩, d⟩ => ⟨⟨σ', Allocated.up hm.1 hle al⟩, d⟩

theorem CallocSpec.up (h : CallocSpec rt S) (hle : S ≤ S') : CallocSpec rt S' := fun σ =>
  Spec.weaken (h σ) (fun _ ⟨a, r⟩ => ⟨RtPre.down hle a, r⟩)
    fun _ _ hm ⟨⟨σ', al, z⟩, d⟩ => ⟨⟨σ', Allocated.up hm.1 hle al, z⟩, d⟩

theorem ReallocSpec.up (h : ReallocSpec rt S) (hle : S ≤ S') : ReallocSpec rt S' := fun σ n0 =>
  Spec.weaken (h σ n0)
    (fun _ ⟨a, l, mp, nw, ns, ps, d⟩ =>
      ⟨RtPre.down hle a, l, mp, nw, fun i hi hs => ns i hi (scratch_mono a.1 hle hs), ps, d⟩)
    fun m _ hm ⟨⟨σ', hc, hk⟩, d⟩ =>
      ⟨⟨σ', hc.imp (fun ⟨a, b, c⟩ => ⟨a, RtPost.up hm.1.1 hle b, c⟩)
        fun ⟨a, b, c, e, f, g⟩ => ⟨a, RtPostRel.up hm.1.1 hle b,
          Handed.up hm.1 (fun q hq => by
            obtain ⟨i, hi, rfl⟩ := InRange.offset hq
            exact hm.2.2.2.2.1 i hi) c, e, f, g⟩, hk⟩, d⟩

theorem PosixMemalignSpec.up (h : PosixMemalignSpec rt S) (hle : S ≤ S') :
    PosixMemalignSpec rt S' := fun σ =>
  Spec.weaken (h σ)
    (fun _ ⟨⟨a, k, mp, nw, ns, ga, ps⟩, d⟩ =>
      ⟨⟨RtPre.down hle a, k, mp, nw,
        fun i hi => ⟨(ns i hi).1, fun hs => (ns i hi).2 (scratch_mono a.1 hle hs)⟩, ga, ps⟩, d⟩)
    fun _ _ hm ⟨⟨σ', hc, hk⟩, d⟩ =>
      ⟨⟨σ', hc.imp (fun ⟨e, q, a, b, c, hh, f, g⟩ =>
          ⟨e, q, RtPost.up hm.1.1.1 hle a, b, c, Handed.up hm.1.1 (fun _ h => h.elim) hh, f, g⟩)
        fun ⟨e, a, b⟩ => ⟨e, RtPost.up hm.1.1.1 hle a, b⟩, hk⟩, d⟩

theorem FreeSpec.up (h : FreeSpec rt S) (hle : S ≤ S') : FreeSpec rt S' := fun σ n =>
  Spec.weaken (h σ n) (fun _ ⟨⟨a, r⟩, d⟩ => ⟨⟨RtPre.down hle a, r.imp_right fun ⟨l, mp, nw, ns⟩ =>
      ⟨l, mp, nw, fun i hi hs => ns i hi (scratch_mono a.1 hle hs)⟩⟩, d⟩)
    fun _ _ hm ⟨⟨σ', hc, hk⟩, d⟩ =>
      ⟨⟨σ', hc.imp (fun ⟨a, b, c⟩ => ⟨a, RtPost.up hm.1.1.1 hle b, c⟩)
        fun ⟨a, b, c⟩ => ⟨a, RtPostRel.up hm.1.1.1 hle b, c⟩, hk⟩, d⟩

/-- The statics at a setup's entry, with less stack. -/
theorem StaticsReady.down {σ : RtState} {m : MachineData} {rs : List (BitVec 64 × Nat)} {R : BitVec 64 → Prop} (hs : StackOk m S') (hle : S ≤ S')
    (h : StaticsReady S' σ rs R m) : StaticsReady S σ rs R m :=
  ⟨h.1, h.2.1, fun r hr p hp => ⟨fun h' => (h.2.2 r hr p hp).1 (scratch_mono hs hle h'), (h.2.2 r hr p hp).2⟩⟩

/-- `__errno_location`'s GOT slot at a setup's entry, with less stack. -/
theorem OnceErrnoSlot.down {m : MachineData} (hs : StackOk m S') (hle : S ≤ S') (h : OnceErrnoSlot S' m) : OnceErrnoSlot S m :=
  ⟨h.1, h.2.1, fun i hi hr => h.2.2 i hi (scratch_mono hs hle hr)⟩

/-- What `Once::call` reads for a setup, with less stack. -/
theorem OnceVtable.down {σ : RtState} {vt cl : Label} {word : BitVec 64} {m : MachineData} (hs : StackOk m S') (hle : S ≤ S')
    (h : OnceVtable S' σ vt cl word m) : OnceVtable S σ vt cl word m :=
  ⟨h.1, h.2.1, fun p hp => ⟨fun h' => (h.2.2 p hp).1 (scratch_mono hs hle h'), (h.2.2 p hp).2⟩⟩

/-- `hashmap_random_keys`' entry state, with less stack. -/
theorem RandomInit.down {σ : RtState} {m : MachineData} (hs : StackOk m S') (hle : S ≤ S') (h : RandomInit S' σ m) : RandomInit S σ m :=
  let ⟨a, b, c, d, e, f, g, i⟩ := h
  ⟨a, b, c, d, e, f, fun r hr => ⟨(g r hr).1, fun j hj =>
    ⟨fun h' => ((g r hr).2 j hj).1 (scratch_mono hs hle h'), ((g r hr).2 j hj).2⟩⟩, i⟩

/-- What `TOPOLOGY`'s setup reads of the image, with less stack. -/
theorem TopoImage.down {σ : RtState} {tb : BitVec 64} {m : MachineData} (hs : StackOk m S') (hle : S ≤ S') (h : TopoImage S' σ tb m) :
    TopoImage S σ tb m :=
  ⟨fun r hr => let ⟨a, b, c⟩ := h.1 r hr
    ⟨a, b, fun p hp => ⟨fun h' => (c p hp).1 (scratch_mono hs hle h'), (c p hp).2⟩⟩, h.2⟩

/-- `POOL`'s setup's statics apart from what it writes first, with less stack. -/
theorem PoolInitSep.down {σ : RtState} {m : MachineData} (hs : StackOk m S') (hle : S ≤ S') (h : PoolInitSep S' σ m) : PoolInitSep S σ m :=
  let ⟨a, b, c, d⟩ := h
  ⟨a, fun q hq => ⟨fun h' => (b q hq).1 (scratch_mono hs hle h'), (b q hq).2⟩, c,
    fun q hq => ⟨fun h' => (d q hq).1 (scratch_mono hs hle h'), (d q hq).2⟩⟩

/-- `SPAWN_HOOKS`' `tls_index`, with less stack. -/
theorem SpawnHooksIndex.down {σ : RtState} {tb : BitVec 64} {m : MachineData} (hs : StackOk m S') (hle : S ≤ S')
    (h : SpawnHooksIndex S' σ tb m) : SpawnHooksIndex S σ tb m :=
  let ⟨a, b, c, d⟩ := h
  ⟨a, b, c, fun q hq => ⟨fun h' => (d q hq).1 (scratch_mono hs hle h'), (d q hq).2⟩⟩

/-- The GOT slots of a setup that spawns, with less stack. -/
theorem PoolSlots.down {σ : RtState} {tb : BitVec 64} {m : MachineData} (hs : StackOk m S') (hle : S ≤ S') (h : PoolSlots S' σ tb m) :
    PoolSlots S σ tb m := fun l hl =>
  let ⟨a, b, c⟩ := h l hl
  ⟨a, b, fun q hq => ⟨fun h' => (c q hq).1 (scratch_mono hs hle h'), (c q hq).2⟩⟩

/-- What a setup that spawns reads of the image, with less stack. -/
theorem PoolImage.down {σ : RtState} {tb : BitVec 64} {m : MachineData} (hs : StackOk m S') (hle : S ≤ S') (h : PoolImage S' σ tb m) :
    PoolImage S σ tb m :=
  ⟨fun r hr => let ⟨a, b, c⟩ := h.1 r hr
    ⟨a, b, fun p hp => ⟨fun h' => (c p hp).1 (scratch_mono hs hle h'), (c p hp).2⟩⟩, h.2⟩

/-- What a new worker's start reads of the image, with less stack. -/
theorem WorkerImage.down {σ : RtState} {tb : BitVec 64} {m : MachineData} (hs : StackOk m S') (hle : S ≤ S') (h : WorkerImage S' σ tb m) :
    WorkerImage S σ tb m :=
  ⟨fun r hr => let ⟨a, b, c⟩ := h.1 r hr
    ⟨a, b, fun p hp => ⟨fun h' => (c p hp).1 (scratch_mono hs hle h'), (c p hp).2⟩⟩, h.2⟩

/-- An end of `TOPOLOGY`'s setup, with more stops. -/
theorem TopologyInitEnd.imp {Stp Stp' : MachineState → Prop} {st : MachineState} (h1 : Stp st → Stp' st) : TopologyInitEnd Stp st → TopologyInitEnd Stp' st
  | .stop h => .stop (h1 h)
  | .request h => .request h
  | .mounts h c t ht h0 hr => .mounts h c t ht h0 hr
  | .mount h hn => .mount h hn

theorem TopologyInitSpec.up {tb : BitVec 64} (h : TopologyInitSpec rt S tb) (hle : S ≤ S') :
    TopologyInitSpec rt S' tb := fun σ m ⟨a, tl, mp, nw, ns, ga, w, sr, sk, u, ov, ri, ti, er, r⟩ =>
  (h σ m ⟨RtPre.down hle a, tl, mp, nw, fun p hp => ⟨fun hs => (ns p hp).1 (scratch_mono a.1 hle hs), (ns p hp).2⟩, ga, w,
      StaticsReady.down a.1 hle sr, StaticsReady.down a.1 hle sk, u, OnceVtable.down a.1 hle ov, RandomInit.down a.1 hle ri,
      TopoImage.down a.1 hle ti, OnceErrnoSlot.down a.1 hle er, r⟩).mono
    fun _ hs => hs.imp_left fun ⟨p1, p2, σ', T, x, y⟩ => ⟨p1, p2, σ', T, RtPost.up a.1 hle x, y⟩

theorem PoolInitSpec.up {tb : BitVec 64} {off : Nat} (h : PoolInitSpec rt S tb off) (hle : S ≤ S') :
    PoolInitSpec rt S' tb off := fun σ T m hm => by
  refine (h σ T m ?_).mono fun _ h' => h'.imp_left fun ⟨h1, h2, σ', p, wp, a, tl, b, c, d, al, cl, su, e, f, g, r⟩ =>
    ⟨h1, h2, σ', p, wp, RtPost.up hm.1.1 hle a, tl, b, c, d, al, cl, su,
      fun q hq => let ⟨x, y, _⟩ := e q hq; ⟨x, y, not_scratchRet_of_fresh hm.1 x⟩, f,
      fun i h1 h2 => let ⟨sa, hc, hw, hl⟩ := g i h1 h2
        ⟨sa, fun q hr => let ⟨x, y, _, z, w⟩ := hc q hr
          ⟨x, y, not_scratchRet_of_fresh hm.1 x, z, w⟩,
          fun q hr => let ⟨x, mp, y, _, z, w⟩ := hw q hr
          ⟨x, mp, y, not_scratchRet_of_fresh hm.1 x, z, w⟩, hl⟩, r⟩
  obtain ⟨a, tl, ti, wi, t, lt, u, np, sp, ov, mp, nw, ns, ga, st, er, r⟩ := hm
  exact ⟨RtPre.down hle a, tl, ti, wi, t, lt, u, np, PoolInitSep.down a.1 hle sp, OnceVtable.down a.1 hle ov, mp, nw,
    fun p hp => ⟨fun hs => (ns p hp).1 (scratch_mono a.1 hle hs), (ns p hp).2⟩, ga,
    fun hT => let ⟨x, y, z, sr, si, sl, im, wi⟩ := st hT
      ⟨x, y, z, StaticsReady.down a.1 hle sr, SpawnHooksIndex.down a.1 hle si, PoolSlots.down a.1 hle sl, PoolImage.down a.1 hle im,
        WorkerImage.down a.1 hle wi⟩, OnceErrnoSlot.down a.1 hle er, r⟩

/-- **The covariant contracts at a larger budget**: every contract of `Contracts` but `drain`'s and
`Once::call`'s holds at each budget above `S` from its instance at `S`. -/
theorem contracts_up {tb cell : BitVec 64} {off : Nat} (h : Contracts rt S tb cell off)
    (hle : S ≤ S') :
    MemcpySpec rt S' ∧ MemmoveSpec rt S' ∧ MemsetSpec rt S' ∧ BcmpSpec S' ∧
      MallocSpec rt S' ∧ CallocSpec rt S' ∧ ReallocSpec rt S' ∧ PosixMemalignSpec rt S' ∧
      FreeSpec rt S' ∧
      FutexWakeSpec S' ∧ TlsGetAddrSpec rt S' tb ∧ PltJmp "__tls_get_addr" ∧ Log10Spec rt S' ∧
      CxaThreadAtexitSpec rt S' ∧
      TopologyInitSpec rt S' tb ∧ PoolInitSpec rt S' tb off :=
  let ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, _⟩ := h
  ⟨MemcpySpec.up h1 hle, MemmoveSpec.up h2 hle, MemsetSpec.up h3 hle, BcmpSpec.up h4 hle, MallocSpec.up h5 hle, CallocSpec.up h6 hle, ReallocSpec.up h7 hle, PosixMemalignSpec.up h8 hle,
    FreeSpec.up h9 hle, FutexWakeSpec.up h10 hle, TlsGetAddrSpec.up h11 hle, h12, Log10Spec.up h13 hle, CxaThreadAtexitSpec.up h14 hle, TopologyInitSpec.up h15 hle, PoolInitSpec.up h16 hle⟩

/-- **The runtime's contracts at every budget from `S` to the workers' `Sw`**: the end statements'
`RuntimeContracts` gives the whole of `Contracts` at each such budget, so every call site takes its
budget from the one the end statements name. -/
theorem RuntimeContracts.contracts {Sw : Nat} {tb cell : BitVec 64} {off : Nat}
    (h : RuntimeContracts rt S Sw tb cell off) (hle : S ≤ S') (hw : S' ≤ Sw) :
    Contracts rt S' tb cell off :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := contracts_up h.1 hle
  ⟨⟨Nat.le_trans h.1.1.1 hle, h.1.1.2⟩, h.1.2.1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h.2.1 S' hle hw, h.2.2 S'⟩

end

end

#guard_axioms contracts_up
#guard_axioms RuntimeContracts.contracts

end ProverAsm.Runtime
