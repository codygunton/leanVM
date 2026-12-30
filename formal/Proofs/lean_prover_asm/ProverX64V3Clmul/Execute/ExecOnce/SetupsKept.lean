module

public import ProverAsm.Contract.Prove.SetupsSet
public import ProverX64V3Clmul.Execute.ExecOnce.KeptLate
import ProverX64V3Clmul.Execute.ExecOnce.KeptStep
import ProverAsm.Contract.Prove.ReadyVocab
import all ProverX64V3Clmul.Execute.ExecOnce.KeptLate
import ProverAsm.Heavy

/-!
# `TOPOLOGY` and `POOL` between two calls of Prove (x86-64)

**Scope.** The pinned shim's C entry, x86-64.

`KeptState` allows both cells fresh and both set up. So it does not say by itself that a later call finds them set up. What it gives:

- **`KeptState.setupsSet`**: if `POOL` is set up in a kept state, then `TOPOLOGY` is too (`SetupsSet`);
- **`KeptState.setupStatics`**: the steps between two calls (`Between`) do not change a byte of the two cells;
- **`TopologySet.between`**, **`SetupsSet.between`**: so what is set up at a return is set up at the entry of the next call.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Hints (GPowHdr)

public section

/-- `TOPOLOGY` is set where its bytes are as in a memory where it is set. -/
theorem _root_.ProverAsm.Contract.Prove.TopologySet.of_same [Kraken.Labels] {d d' : DataMem} (h : TopologySet d) (hs : ∀ q, InRange (addrOf topologyLabel) 24 q → d'.get? q = d.get? q) : TopologySet d' :=
  h.imp fun _ h ↦ ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi ↦ hs _ (inRange_offset (Nat.lt_of_lt_of_le hi (by decide)))

/-- `POOL`'s cell is not set up where its bytes are as in a memory where it is not. -/
theorem _root_.ProverAsm.Runtime.PoolUninit.of_same [Kraken.Labels] {d d' : DataMem} (h : PoolUninit d) (hs : ∀ q, InRange (addrOf poolLabel) 16 q → d'.get? q = d.get? q) : PoolUninit d' :=
  WordAt.of_agree h fun i hi ↦ by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) from (BitVec.ofNat_add ..).symm]
    exact hs _ (inRange_offset (by omega))

section
variable [Host] {rt : Runtime} {σ σ' : RtState} {M : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat} {t : Option GPowHdr} {m m' : MachineData}

/-- **In a ready state with `POOL` set up, `TOPOLOGY` is set too.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ReadyState.setupsSet {cell : BitVec 64} {d : DataMem} (h : ReadyState σ tb cell off M d) (hu : ¬ PoolUninit d) : SetupsSet d where
  topo := h.pool.elim (fun h ↦ absurd h.once hu) fun ⟨T, _, _, _, _, _, hR, _⟩ ↦ ⟨T, hR.1.1⟩
  pool := hu

/-- **In a kept state with `POOL` set up, `TOPOLOGY` is set too.** -/
theorem KeptState.setupsSet (h : KeptState σ tb off M t m) (hu : ¬ PoolUninit m.dmem) : SetupsSet m.dmem :=
  h.ready.setupsSet hu

/-- A byte of a static that a call reads is mapped in a kept state, and none of the runtime's. -/
private theorem kept_stat (h : KeptState σ tb off M t m) {q : BitVec 64} (hq : StatByte tb q) : (m.dmem.get? q).isSome ∧ ¬ σ.own q := by
  obtain ⟨r, hr, hx⟩ := stat_image hq
  have hr : r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb := by
    simp only [List.mem_append] at hr ⊢
    tauto
  exact ⟨BarFix.mapped (h.image r hr).1 hx, ((h.image r hr).2 _ hx).1⟩

/-- **A late step of the pool's threads does not change the statics that a call reads.** `hlk`: the linked file. -/
theorem KeptState.lateStatics (h : KeptState σ tb off M t m) (hr : RtAt rt σ m.dmem) (hlk : LinkOk proveImageAll) (s : LateStep rt tb off M σ m.dmem σ' m'.dmem)
    {l : Kraken.Label × Nat} (hl' : l ∈ readyStatics) {q : BitVec 64} (hq : InRange (addrOf l.1) l.2 q) : m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨T, pool, wp, sc, h2, N, hl⟩ := s
  have R := h.ready
  obtain ⟨-, -, hR, -, hc⟩ := id N
  have stat := fun {q} (hq : StatByte tb q) ↦ kept_stat h hq
  have memM : ∀ {q}, M q → ¬ σ.own q := fun hq ↦ (h.safe _ hq).1
  have hoff : ∀ q, DispatchReads pool wp T (tb + addrOf workerIdDtpoffLabel) m.dmem q → ¬ σ.own q := by
    rintro q (hq | hq | hq | hq | hq)
    · exact memM (hc q (.inl hq)).1
    · exact (stat (stat_ready (l := (topologyLabel, 24)) (by decide +kernel) (Nat.lt_of_lt_of_le hq (by decide)))).2
    · exact (stat (stat_ready (l := (poolLabel, 16)) (by decide +kernel) (Nat.lt_of_lt_of_le hq (by decide)))).2
    · exact memM (R.thread q (.inr (.inl hq)))
    · exact (stat (stat_ready (l := (globalPanicCountLabel, 8)) (by decide +kernel) hq)).2
  obtain ⟨a, b⟩ := stat (stat_ready hl' hq)
  refine hl.eq a b fun hf ↦ (late_kind h2 N (late_ctx h2 hr hR hoff hl) hf).elim (fun hf ↦ hf.2 (.inr (.inl ⟨l, hl', hq⟩))) ?_
  -- a static that the threads' start writes is another one, and two statics of the image are apart
  rintro ⟨s, hs, hx⟩
  have w : ∀ {a : Kraken.Label × Nat}, a ∈ proveImageAll.statics → NoWrap (addrOf a.1) a.2 := fun ha ↦ hlk.noWrap (addrOf _, _) (List.mem_append_right _ (List.mem_map.mpr ⟨_, ha, rfl⟩))
  have hls := ready_listed.1 l hl'
  exact ProverAsm.Runtime.apart_off (hlk.apart l hls s (ready_listed.2.1 s hs) fun e ↦ ready_not_start l hl' (e ▸ hs)) (w hls) (w (ready_listed.2.1 s hs)) hq hx

/-- **The steps between two calls do not change the statics that a call reads**, `TOPOLOGY` and `POOL` among them. -/
theorem KeptState.setupStatics (h : KeptState σ tb off M t m) (hr : RtAt rt σ m.dmem) (hlk : LinkOk proveImageAll)
    (hx : ∀ r ∈ execOnly.readOnly, ∀ w ∈ proveImage.writable ++ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q)
    (B : Between rt tb off M σ m σ' m') : ∀ l ∈ readyStatics, ∀ q, InRange (addrOf l.1) l.2 q → m'.dmem.get? q = m.dmem.get? q := fun l hl q hq ↦ by
  induction B with
  | refl => rfl
  | late B1 s ih =>
    obtain ⟨_, h1, r1⟩ := h.between hr hlk hx B1
    exact (h1.lateStatics r1 hlk s hl hq).trans ih
  | caller B1 s ih =>
    obtain ⟨t1, h1, -⟩ := h.between hr hlk hx B1
    refine ((s t1 h1).quiet.same q (.inl (.inr ⟨(addrOf l.1, l.2), ?_, hq⟩))).trans ih
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨l, ready_listed.1 l hl, rfl⟩))

/-- **`TOPOLOGY` set at a return is set at the entry of the next call.** -/
theorem _root_.ProverAsm.Contract.Prove.TopologySet.between (hs : TopologySet m.dmem) (h : KeptState σ tb off M t m) (hr : RtAt rt σ m.dmem) (hlk : LinkOk proveImageAll)
    (hx : ∀ r ∈ execOnly.readOnly, ∀ w ∈ proveImage.writable ++ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q)
    (B : Between rt tb off M σ m σ' m') : TopologySet m'.dmem :=
  hs.of_same (h.setupStatics hr hlk hx B (topologyLabel, 24) (by decide +kernel))

/-- **Both cells set up at a return are set up at the entry of the next call.** -/
theorem _root_.ProverAsm.Contract.Prove.SetupsSet.between (hs : SetupsSet m.dmem) (h : KeptState σ tb off M t m) (hr : RtAt rt σ m.dmem) (hlk : LinkOk proveImageAll)
    (hx : ∀ r ∈ execOnly.readOnly, ∀ w ∈ proveImage.writable ++ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q)
    (B : Between rt tb off M σ m σ' m') : SetupsSet m'.dmem where
  topo := hs.topo.between h hr hlk hx B
  pool := fun hu ↦ hs.pool (hu.of_same fun q hq ↦ (h.setupStatics hr hlk hx B (poolLabel, 16) (by decide +kernel) q hq).symm)

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.setupsSet
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.KeptState.setupStatics
#guard_axioms ProverAsm.Contract.Prove.TopologySet.between
#guard_axioms ProverAsm.Contract.Prove.SetupsSet.between
