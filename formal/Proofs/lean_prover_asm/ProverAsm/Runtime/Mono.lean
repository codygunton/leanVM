module

public import Bridge.ProverAsm.Statement.Runtime
public import Elf.X64.Sym.Bytes
import ProverAsm.Heavy

/-!
# The runtime's contracts at a larger stack budget

A contract at the stack budget `S` assumes that the callee uses at most `S` bytes below its RSP. Most
contracts hold at every larger budget `S'` once they hold at `S`: their precondition asks for more
stack (`RtPre`, `StackOk` and the caller's objects off the larger scratch stack), and their
postcondition allows more writes below RSP (`RtPost`, `UpToScratch`). A byte the runtime hands out was
its own or unmapped at the call, so it is off the larger scratch stack too, which `RtPre` keeps from the
runtime's memory and `StackOk` maps (`not_scratchRet_of_fresh`).

`contracts_up` gives the sixteen such contracts of `Contracts` at `S'` from `Contracts` at `S`.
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

theorem RtPost.up {G : BitVec 64 → Prop} (hs : StackOk m S') (hle : S ≤ S')
    (h : RtPost rt S σ σ' G m m') : RtPost rt S' σ σ' G m m' :=
  let ⟨hsv, hi, hl, hso, ho, hg⟩ := h
  ⟨hsv, hi, hl, SameOutside.mono hso fun _ hp => hp.imp_right (Or.imp_left (scratch_mono' hs hle)), ho, hg⟩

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

theorem Allocated.up {p : BitVec 64} {n : Nat} {al : BitVec 64 → Prop} (hpre : RtPre rt S' σ m)
    (hle : S ≤ S') (h : Allocated rt S σ σ' m m' p n al) : Allocated rt S' σ σ' m m' p n al :=
  ⟨RtPost.up hpre.1 hle h.1,
    h.2.1.imp id fun ⟨a, b, c, d⟩ => ⟨a, Handed.up hpre (fun _ h => h.elim) b, c, d⟩, h.2.2⟩

/-! ## The setups' entry facts at a smaller budget -/

theorem TopoReady.down (hs : StackOk m S') (hle : S ≤ S') (h : TopoReady S' σ m) : TopoReady S σ m :=
  h.imp_left fun ⟨w, o, v, nv, hv⟩ =>
    ⟨w, o, v, nv, fun p hp => ⟨fun hsc => (hv p hp).1 (scratch_mono hs hle hsc), (hv p hp).2⟩⟩

theorem PoolFresh.down (hs : StackOk m S') (hle : S ≤ S') (h : PoolFresh S' σ m) : PoolFresh S σ m :=
  let ⟨w, o, v, nv, hv⟩ := h
  ⟨w, o, v, nv, fun p hp => ⟨fun hsc => (hv p hp).1 (scratch_mono hs hle hsc), (hv p hp).2⟩⟩

theorem HrkStatics.down (hs : StackOk m S') (hle : S ≤ S') (h : HrkStatics S' σ m) : HrkStatics S σ m :=
  fun r hr => let ⟨a, b, c⟩ := h r hr
    ⟨a, b, fun i hi => ⟨fun hsc => (c i hi).1 (scratch_mono hs hle hsc), (c i hi).2⟩⟩

theorem RandomInit.down (hs : StackOk m S') (hle : S ≤ S') (h : RandomInit S' σ m) : RandomInit S σ m :=
  let ⟨rs, a, b, c, d, e, f⟩ := h
  ⟨rs, a, b, c, d, e, fun r hr => ⟨(f r hr).1, fun i hi =>
    ⟨fun hsc => ((f r hr).2 i hi).1 (scratch_mono hs hle hsc), ((f r hr).2 i hi).2⟩⟩⟩

theorem TopoKeys.down {tb : BitVec 64} (hs : StackOk m S') (hle : S ≤ S') (h : TopoKeys S' σ tb m) :
    TopoKeys S σ tb m :=
  let ⟨mp, nw, hk, hd⟩ := h
  ⟨mp, nw, fun p hp => let ⟨a, b, c, d, e⟩ := hk p hp
      ⟨fun hsc => a (scratch_mono hs hle hsc), b, c, d, e⟩,
    hd.imp_right fun ⟨x, y⟩ => ⟨HrkStatics.down hs hle x, RandomInit.down hs hle y⟩⟩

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

theorem SpecOrStopIn.weaken {Stp : MachineState → Prop} {e : Int64} {P P' : MachineData → Prop}
    {Q Q' : MachineData → MachineData → Prop} (h : SpecOrStopIn Stp e P Q) (hP : ∀ m, P' m → P m)
    (hQ : ∀ m m', P' m → Q m m' → Q' m m') : SpecOrStopIn Stp e P' Q' :=
  fun m hm => Eventually.mono (h m (hP m hm)) fun _ hs => hs.imp_left fun ⟨a, b, c⟩ => ⟨a, b, hQ _ _ hm c⟩

theorem MemcpySpec.up (h : MemcpySpec S) (hle : S ≤ S') : MemcpySpec S' :=
  Spec.weaken h (fun _ ⟨a, b, c⟩ => ⟨a, StackOk.down b hle, c⟩)
    fun _ _ hm ⟨u, d⟩ => ⟨UpToScratch.up hm.2.1 hle u, d⟩

theorem MemsetSpec.up (h : MemsetSpec S) (hle : S ≤ S') : MemsetSpec S' :=
  Spec.weaken h (fun _ ⟨a, b, c⟩ => ⟨a, StackOk.down b hle, c⟩)
    fun _ _ hm ⟨u, d⟩ => ⟨UpToScratch.up hm.2.1 hle u, d⟩

theorem MemmoveSpec.up (h : MemmoveSpec S) (hle : S ≤ S') : MemmoveSpec S' :=
  Spec.weaken h (fun _ ⟨⟨a, r⟩, d⟩ => ⟨⟨StackOk.down a hle, r⟩, d⟩)
    fun _ _ hm ⟨u, d⟩ => ⟨UpToScratch.up hm.1.1 hle u, d⟩

theorem BcmpSpec.up (h : BcmpSpec S) (hle : S ≤ S') : BcmpSpec S' :=
  Spec.weaken h (fun _ ⟨a, r⟩ => ⟨StackOk.down a hle, r⟩)
    fun _ _ hm ⟨e, so, sv⟩ => ⟨e, SameOutside.mono so fun _ => scratch_mono' hm.1 hle, sv⟩

theorem FutexWakeSpec.up (h : FutexWakeSpec S) (hle : S ≤ S') : FutexWakeSpec S' :=
  Spec.weaken h (fun _ ⟨⟨a, r⟩, d⟩ => ⟨⟨StackOk.down a hle, r⟩, d⟩)
    fun _ _ hm ⟨⟨so, sv⟩, d⟩ => ⟨⟨SameOutside.mono so fun _ => scratch_mono' hm.1.1 hle, sv⟩, d⟩

theorem Log10Spec.up (h : Log10Spec S) (hle : S ≤ S') : Log10Spec S' :=
  Spec.weaken h (fun _ a => StackOk.down a hle)
    fun _ _ hm ⟨so, sv⟩ => ⟨SameOutside.mono so fun _ => scratch_mono' hm hle, sv⟩

theorem TlsGetAddrSpec.up {tb : BitVec 64} (h : TlsGetAddrSpec rt S tb) (hle : S ≤ S') :
    TlsGetAddrSpec rt S' tb := fun σ =>
  Spec.weaken (h σ) (fun _ ⟨a, r⟩ => ⟨RtPre.down hle a, r⟩)
    fun _ _ hm ⟨⟨σ', p, l, x⟩, d⟩ => ⟨⟨σ', RtPost.up hm.1.1 hle p, l, x⟩, d⟩

theorem CxaThreadAtexitSpec.up (h : CxaThreadAtexitSpec rt S) (hle : S ≤ S') :
    CxaThreadAtexitSpec rt S' := fun σ =>
  Spec.weaken (h σ) (fun _ ⟨a, r⟩ => ⟨RtPre.down hle a, r⟩)
    fun _ _ hm ⟨⟨σ', p, l⟩, d⟩ => ⟨⟨σ', RtPost.up hm.1.1 hle p, l⟩, d⟩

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
        fun ⟨a, b, c, e, f, g⟩ => ⟨a, RtPost.up hm.1.1 hle b,
          Handed.up hm.1 (fun q hq => by
            obtain ⟨i, hi, rfl⟩ := InRange.offset hq
            exact hm.2.2.2.2.1 i hi) c, e, f, g⟩, hk⟩, d⟩

theorem PosixMemalignSpec.up (h : PosixMemalignSpec rt S) (hle : S ≤ S') :
    PosixMemalignSpec rt S' := fun σ =>
  Spec.weaken (h σ)
    (fun _ ⟨a, k, mp, nw, ns, ga, ps, d⟩ =>
      ⟨RtPre.down hle a, k, mp, nw,
        fun i hi => ⟨(ns i hi).1, fun hs => (ns i hi).2 (scratch_mono a.1 hle hs)⟩, ga, ps, d⟩)
    fun _ _ hm ⟨⟨σ', hc, hk⟩, d⟩ =>
      ⟨⟨σ', hc.imp (fun ⟨e, q, a, b, c, hh, f, g⟩ =>
          ⟨e, q, RtPost.up hm.1.1 hle a, b, c, Handed.up hm.1 (fun _ h => h.elim) hh, f, g⟩)
        fun ⟨e, a, b⟩ => ⟨e, RtPost.up hm.1.1 hle a, b⟩, hk⟩, d⟩

theorem FreeSpec.up (h : FreeSpec rt S) (hle : S ≤ S') : FreeSpec rt S' := fun σ n =>
  Spec.weaken (h σ n) (fun _ ⟨⟨a, r⟩, d⟩ => ⟨⟨RtPre.down hle a, r⟩, d⟩)
    fun _ _ hm ⟨⟨σ', hc, hk⟩, d⟩ =>
      ⟨⟨σ', hc.imp (fun ⟨a, b, c⟩ => ⟨a, RtPost.up hm.1.1.1 hle b, c⟩)
        fun ⟨a, b, c⟩ => ⟨a, RtPost.up hm.1.1.1 hle b, c⟩, hk⟩, d⟩

theorem TlsAccessSpec.up {tls : Label → BitVec 64} {ld : Label} {pc pc' : Int64}
    (h : TlsAccessSpec rt S tls ld pc pc') (hle : S ≤ S') : TlsAccessSpec rt S' tls ld pc pc' :=
  fun σ m hpre hdf hix hsc =>
    Eventually.mono (h σ m (RtPre.down (by omega) hpre) hdf hix
        fun i hi hs => hsc i hi (scratch_mono hpre.1 (by omega) hs))
      fun _ ⟨a, b, c, ⟨σ', p, l⟩, hk, x⟩ => ⟨a, b, c, ⟨σ', RtPost.up hpre.1 (by omega) p, l⟩, hk, x⟩

theorem TlsAccesses.up {tls : Label → BitVec 64} (h : TlsAccesses rt S tls) (hle : S ≤ S') :
    TlsAccesses rt S' tls :=
  fun k ld hk => (h k ld hk).up hle

theorem HashmapRandomKeysSpec.up (h : HashmapRandomKeysSpec rt S) (hle : S ≤ S') :
    HashmapRandomKeysSpec rt S' := fun σ =>
  SpecOrStopIn.weaken (h σ)
    (fun _ ⟨a, df, hs, ri⟩ =>
      ⟨RtPre.down hle a, df, HrkStatics.down a.1 hle hs, RandomInit.down a.1 hle ri⟩)
    fun _ _ hm ⟨⟨σ', p, rest⟩, d⟩ => ⟨⟨σ', RtPost.up hm.1.1 hle p, rest⟩, d⟩

theorem TopologyInitSpec.up {tb : BitVec 64} (h : TopologyInitSpec rt S tb) (hle : S ≤ S') :
    TopologyInitSpec rt S' tb := fun σ =>
  SpecOrStopIn.weaken (h σ)
    (fun _ ⟨a, mp, nw, ns, ga, df, al, rd, tk⟩ =>
      ⟨RtPre.down hle a, mp, nw,
        fun p hp => ⟨fun hs => (ns p hp).1 (scratch_mono a.1 hle hs), (ns p hp).2⟩, ga, df, al,
        TopoReady.down a.1 hle rd, tk.imp_right (TopoKeys.down a.1 hle)⟩)
    fun _ _ hm ⟨σ', T, a, b⟩ => ⟨σ', T, RtPost.up hm.1.1 hle a, b⟩

theorem PoolInitSpec.up {off : Nat} (h : PoolInitSpec rt S off) (hle : S ≤ S') :
    PoolInitSpec rt S' off := fun σ T =>
  SpecOrStopIn.weaken (h σ T)
    (fun _ ⟨a, t, u, np, mp, nw, ns, ga, df, al⟩ =>
      ⟨RtPre.down hle a, t, PoolFresh.down a.1 hle u, np,
        mp, nw, fun p hp hs => ns p hp (scratch_mono a.1 hle hs), ga, df, al⟩)
    fun _ _ hm ⟨σ', p, wp, tbs, a, b, c, d, e, f, g, hk⟩ =>
      ⟨σ', p, wp, tbs, RtPost.up hm.1.1 hle a, b, c, d,
        fun q hq => let ⟨x, y, _⟩ := e q hq; ⟨x, y, not_scratchRet_of_fresh hm.1 x⟩, f,
        fun i h1 h2 => let ⟨sa, hw⟩ := g i h1 h2
          ⟨sa, fun q hr => let ⟨x, y, _, z, w⟩ := hw q hr
            ⟨x, y, not_scratchRet_of_fresh hm.1 x, z, w⟩⟩, hk⟩

/-- **The covariant contracts at a larger budget**: every contract of `Contracts` but `drain`'s and
`Once::call`'s holds at each budget above `S` from its instance at `S`. -/
theorem contracts_up {tb cell : BitVec 64} {off : Nat} (h : Contracts rt S tb cell off)
    (hle : S ≤ S') :
    MemcpySpec S' ∧ MemmoveSpec S' ∧ MemsetSpec S' ∧ BcmpSpec S' ∧
      MallocSpec rt S' ∧ CallocSpec rt S' ∧ ReallocSpec rt S' ∧ PosixMemalignSpec rt S' ∧
      FreeSpec rt S' ∧
      FutexWakeSpec S' ∧ TlsAccesses rt S' (fun d ↦ tb + tlsOff d) ∧ Log10Spec S' ∧
      CxaThreadAtexitSpec rt S' ∧
      TopologyInitSpec rt S' tb ∧ PoolInitSpec rt S' off ∧ HashmapRandomKeysSpec rt S' :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _, _, h18⟩ := h
  ⟨MemcpySpec.up h1 hle, MemmoveSpec.up h2 hle, MemsetSpec.up h3 hle, BcmpSpec.up h4 hle, MallocSpec.up h5 hle, CallocSpec.up h6 hle, ReallocSpec.up h7 hle, PosixMemalignSpec.up h8 hle,
    FreeSpec.up h9 hle, FutexWakeSpec.up h10 hle, TlsAccesses.up h11 hle, Log10Spec.up h12 hle,
    CxaThreadAtexitSpec.up h13 hle, TopologyInitSpec.up h14 hle, PoolInitSpec.up h15 hle,
    HashmapRandomKeysSpec.up h18 hle⟩

/-- **The runtime's contracts at every budget from `S` to the workers' `Sw`**: the end statements'
`RuntimeContracts` gives the whole of `Contracts` at each such budget, so every call site takes its
budget from the one the end statements name. -/
theorem RuntimeContracts.contracts {Sw : Nat} {tb cell : BitVec 64} {off : Nat}
    (h : RuntimeContracts rt S Sw tb cell off) (hle : S ≤ S') (hw : S' ≤ Sw) :
    Contracts rt S' tb cell off :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := contracts_up h.1 hle
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h.2.1 S' hle hw, h.2.2 S', h16⟩

end

end

#guard_axioms contracts_up
#guard_axioms RuntimeContracts.contracts

end ProverAsm.Runtime
