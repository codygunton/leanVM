module

public import ProverAsm.Contract.Prove.Dispatch
public import ProverAsm.EntryChain
public import ProverAsm.Runtime.Hole
public import ProverX64V3Clmul.Runtime.Join

/-!
# The pool's environment across writes elsewhere

A walk's writes, or a copy's, off the bytes a dispatch reads keep the pool's state (`PoolEnv.State.keep`,
`PoolEnv.Ready.keep`), the runtime unchanged, and the bytes a dispatch reads and writes
(`PoolEnv.bytes_congr`, `PoolEnv.writes_congr`).
-/

namespace ProverAsm.Contract.Prove.PoolEnv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64

public section

variable [Kraken.Labels] {E : PoolEnv} {d d' : DataMem}

/-- `d'` agrees with `d` on the bytes the environment of `E` reads in `d`. -/
@[expose] def Same (E : PoolEnv) (d d' : DataMem) : Prop :=
  ∀ q, EnvReads E.T E.pool E.wp E.cell E.tb E.sc d q → d'.get? q = d.get? q

/-- The workers' array is among the bytes read. -/
theorem Same.array (h : E.Same d d') (q : BitVec 64) (hq : InRange E.wp (workerBytes * E.T) q) :
    d'.get? q = d.get? q :=
  h q (.inl (.inl (.inl (.inl (.inr (.inl hq))))))

/-- `TABLES`' 56 bytes and its buffers are among the bytes read. -/
theorem Same.tables (h : E.Same d d') (q : BitVec 64)
    (hq : InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d) q) : d'.get? q = d.get? q :=
  h q (.inl (.inr (.inr (hq.elim .inl fun hq ↦ .inr (.inl hq)))))

/-- `TABLES`' 56 bytes agree. -/
theorem Same.tables56 (h : E.Same d d') : ProverAsm.Statement.X64.Agree d d' (addrOf gPowTablesLabel) 56 :=
  ProverAsm.Statement.X64.agree_of_mem (rs := [(addrOf gPowTablesLabel, 56)])
    (Q := fun q ↦ InRange (addrOf gPowTablesLabel) 56 q) (fun q hq ↦ h.tables q (.inl hq))
    (fun _ ⟨r, hr, hq⟩ ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact hq) (List.mem_singleton_self _)

/-- **The bytes a dispatch writes** are the same in memory that agrees on the bytes it reads. -/
theorem writes_congr (h : E.Same d d') (p : BitVec 64) : E.Writes d' p ↔ E.Writes d p := by
  unfold Writes
  rw [ProverX64V3Clmul.Runtime.poolMem_congr h.array p]

/-- **The bytes a dispatch reads or writes** are the same in memory that agrees on the bytes it reads. -/
theorem bytes_congr (h : E.Same d d') (p : BitVec 64) : E.Bytes d' p ↔ E.Bytes d p := by
  unfold Bytes EnvReads ProveStateReads ProveUninitReads PoolReads DispatchReads
  rw [writes_congr h p, ProverX64V3Clmul.Runtime.poolMem_congr h.array p,
    ProverAsm.Statement.X64.gPowBlocks_congr h.tables56]

/-- What `ProveState` and `ProveStateUninit` share (`IN_TASK`, `TABLES`, the read-only data, the hole). -/
private theorem shared_keep {σ : RtState} {m m' : MachineData} (h : E.Same m.dmem m'.dmem)
    (hk : Kept m.dmem m'.dmem) (hh : HoleKept m m')
    (hin : ProverAsm.Runtime.WordAt m.dmem (E.tb + addrOf inTaskDtpoffLabel) 1 0) (hg : GPowTablesAt σ m.dmem)
    (hrs : RodataSafe σ E.pool E.wp E.T m.dmem proveRo) (hhu : HoleUnmapped m.dmem) :
    ProverAsm.Runtime.WordAt m'.dmem (E.tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ m'.dmem ∧
      RodataSafe σ E.pool E.wp E.T m'.dmem proveRo ∧ HoleUnmapped m'.dmem :=
  ⟨hin.of_agree fun _ hi ↦ h _ (.inl (.inr (.inl (inRange_add hi)))),
    ProverAsm.Statement.X64.GPowTablesAt.of_agree hg hk h.tables56 fun _ hr ↦
      ProverAsm.Statement.X64.agree_of_mem h.tables (fun _ hq ↦ .inr hq) hr,
    fun r hr ↦ ⟨fun i hi ↦ hk _ ((hrs r hr).1 i hi), fun i hi ↦ ⟨((hrs r hr).2 i hi).1, fun hp ↦
      ((hrs r hr).2 i hi).2 ((ProverX64V3Clmul.Runtime.poolMem_congr h.array _).mp hp)⟩⟩,
    HoleUnmapped.of_kept hhu hh⟩

/-- **`ProveState` across writes elsewhere.** -/
theorem proveState_keep {σ : RtState} {m m' : MachineData}
    (hst : ProveState σ E.T E.pool E.wp E.cell E.tb E.sc m) (h : E.Same m.dmem m'.dmem)
    (hk : Kept m.dmem m'.dmem) (hh : HoleKept m m') :
    ProveState σ E.T E.pool E.wp E.cell E.tb E.sc m' := by
  obtain ⟨htb, hpr, hin, hg, hrs, hap, hhu, hmap⟩ := hst
  obtain ⟨hin', hg', hrs', hhu'⟩ := shared_keep h hk hh hin hg hrs hhu
  refine ⟨htb, PoolReady.of_agree hpr hk (fun q hq _ ↦ h q (.inl (.inl hq))) (fun _ hb ↦ hb) (fun _ hb ↦ hb)
    (fun _ ho ↦ .inl ho), hin', hg', hrs', hap, hhu', fun q hq ↦ hk _ (hmap q ?_)⟩
  unfold EnvReads ProveStateReads ProveUninitReads PoolReads DispatchReads at hq ⊢
  rwa [ProverX64V3Clmul.Runtime.poolMem_congr h.array q,
    ProverAsm.Statement.X64.gPowBlocks_congr h.tables56] at hq

/-- **`ProveStateUninit` across writes elsewhere**, at a call whose stack is the first's. -/
theorem proveStateUninit_keep {S S' : Nat} {σ : RtState} {m m' : MachineData}
    (hst : ProveStateUninit S σ E.T E.pool E.wp E.tb E.sc m) (h : E.Same m.dmem m'.dmem)
    (hk : Kept m.dmem m'.dmem) (hh : HoleKept m m') (hscr : ∀ p, scratchRet m' S' p → scratchRet m S p) :
    ProveStateUninit S' σ E.T E.pool E.wp E.tb E.sc m' := by
  obtain ⟨htb, htopo, ⟨s, hs, hs0⟩, hnp, hpm, hpnw, hpsr, hgot, hin, hg, hrs, hap, hhu⟩ := hst
  obtain ⟨hin', hg', hrs', hhu'⟩ := shared_keep h hk hh hin hg hrs hhu
  refine ⟨htb, ProverX64V3Clmul.Runtime.TopologyAt.of_agree htopo fun _ hi ↦ h _ (.inr (.inl (inRange_add hi))),
    ⟨s, hs.of_agree fun i hi ↦ h _ (.inr (.inr (.inl ?_))), hs0⟩,
    ProverX64V3Clmul.Runtime.NoPanic.of_agree hnp fun _ hi ↦ h _ (.inr (.inr (.inr (.inl (inRange_add hi))))),
    fun i hi ↦ hk _ (hpm i hi), hpnw, fun p hp hr ↦ hpsr p hp (hscr p hr), hgot, hin', hg', hrs', hap, hhu'⟩
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add (by omega)

/-- **A byte of the runtime's or unmapped is no GOT slot's**, so the pool set up in the run is off them. -/
theorem gotApart_fresh {σ : RtState} (hg : GotSlots σ d) {p : BitVec 64} (h : σ.own p ∨ (d.get? p).isNone) :
    GotApart p 1 := by
  intro l hl i hi hq
  have h0 : (gotAddr l + BitVec.ofNat 64 i - p).toNat = 0 := Nat.lt_one_iff.mp hq
  have e := BitVec.sub_add_cancel (gotAddr l + BitVec.ofNat 64 i) p
  rw [BitVec.eq_of_toNat_eq (x := gotAddr l + BitVec.ofNat 64 i - p) (y := 0#64) h0, BitVec.zero_add] at e
  subst e
  obtain ⟨⟨hm, -⟩, -, hno⟩ := hg.1 l hl
  rcases h with h | h
  · exact hno i hi h
  · have := hm i hi
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **The pool's state across writes elsewhere**: memory that keeps the bytes the environment reads and the mapped
bytes, and leaves the hole alone, at a call whose stack is the first's. -/
theorem State.keep {S S' : Nat} {σ : RtState} {m m' : MachineData} (hst : E.State S σ m)
    (h : E.Same m.dmem m'.dmem) (hk : Kept m.dmem m'.dmem) (hh : HoleKept m m')
    (hscr : ∀ p, scratchRet m' S' p → scratchRet m S p) : E.State S' σ m' :=
  hst.imp (fun hst ↦ proveState_keep hst h hk hh) fun hst ↦ proveStateUninit_keep hst h hk hh hscr

/-- **The pool ready across writes elsewhere.** -/
theorem Ready.keep {σ : RtState} (hst : E.Ready σ d) (h : E.Same d d') (hk : Kept d d')
    (hh : ∀ p, InHole p → (d.get? p).isNone → (d'.get? p).isNone) : E.Ready σ d' := fun m' hm' ↦ by
  subst hm'
  exact proveState_keep (hst { m' with dmem := d } rfl) h hk hh

/-- **The dispatch's bytes off a callee's memory**: a callee whose stack is on the first call's, its objects on the
stack or among the first call's, in memory that keeps the bytes the environment reads. -/
theorem Off.keep {S S' : Nat} {rs rs' : List (BitVec 64 × Nat)} {σ : RtState} {m m' : MachineData}
    (ho : E.Off S rs σ m d) (h : E.Same d d') (hscr : ∀ p, scratchRet m' S' p → scratchRet m S p)
    (hrs : ∀ p, InRegions rs' p → scratchRet m S p ∨ InRegions rs p) : E.Off S' rs' σ m' d' :=
  ⟨fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := ho.1 p ((bytes_congr h p).mp hp)
    exact ⟨h1, fun hs ↦ h2 (hscr p hs), fun hr ↦ (hrs p hr).elim h2 h3⟩,
  fun p hp ↦ ho.2 p ((writes_congr h p).mp hp)⟩

end

end ProverAsm.Contract.Prove.PoolEnv
