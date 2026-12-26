module

public import ProverX64V3Clmul.Execute.ExecOnce.RunEnvDisp
public import ProverX64V3Clmul.Execute.SegRun.Launch.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Step

/-!
# `segments::run` part (c): the segments' dispatch is a step of the pool's environment (x86-64)

`launch_env`: `launch_pool`'s hypothesis `hEnv` for the environment `runEnv`, from the pool ready at the launch
(`UpAt`). The dispatch changes memory only at the runtime's bytes, on the call's stack, in the call's blocks, in
`TABLE`'s memory, in the pool's, and where a worker writes that starts or waits (`LateFree`). None of these is a byte
the environment reads but the pool's own and the workers' (`Sofar.reads`, `not_reads`, `tabReads`), and the dispatcher's
fixed bytes are in no block of the pool and none that a worker's start writes (`PoolReady`). So `runEnv_dispatch`
applies.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints

public section

/-- A byte of the pool's memory is in one of its blocks. -/
theorem poolMem_needs [Kraken.Labels] {σ : RtState} {T : Nat} {p wp q : BitVec 64} {d : DataMem}
    (h : PoolMem p wp T d q) : ∃ b, PoolNeeds σ T p wp d b ∧ InRange b.1 b.2 q := by
  obtain ⟨-, h | h | ⟨i, hi, ho, h⟩⟩ := h
  · exact ⟨_, .inl rfl, h⟩
  · exact ⟨_, .inr (.inl rfl), h⟩
  · exact ⟨_, .inr (.inr (.inl ⟨i, hi, ho, rfl⟩)), inRange_parker h⟩

variable [Host] {c : Ctx} {σ σ' : RtState} {lv nb : List Region} {tb tb' : Option GPowHdr} {d d' : DataMem}

/-- **The dispatch as a step of `runEnv`**: `launch_pool`'s `hEnv`. The scratches hold the same lines after it
(`htls'`); of the workers' array the dispatcher's entry is kept (`harr0`), and the others hold what workers that started
since wrote (`hwk`). -/
theorem launch_env (so : Sofar c σ lv tb d) {tb0 : BitVec 64} {off : Nat}
    (hE : c.E = runEnv tb0 off) {p wp : BitVec 64} {lines : Nat → BitVec 64 × Nat}
    (hu : UpAt off σ d c.threads p wp lines) (hT : 2 ≤ c.threads) (hpool : PoolAt p wp c.threads d')
    (hcl : ∃ v, entryClosed ≤ v ∧ WordAt d' (p + BitVec.ofNat 64 poolEntry) 8 v)
    (hwk : Woken c.threads wp σ.thr d d')
    (harr0 : ∀ q, InRange wp workerBytes q → d'.get? q = d.get? q)
    (htls' : TlsScratch σ' c.threads σ.tls off lines d')
    (hthr : SameThreads σ σ') (hk : Kept d d')
    (hso : SameOutside d d' fun q ↦ σ.own q ∨ scratch c.m0 (c.S + segRunFrame) q ∨ InRegions lv q ∨
      TableMem tb' q ∨ (PoolMem p wp c.threads d q ∨ LateFree σ wp c.threads σ.tls q) ∨ (d.get? q).isNone)
    (hown : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone) (hlv : ∀ b ∈ σ.live, b ∈ σ'.live)
    (hla' : LiveApart σ' d')
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (d.get? (b.1 + BitVec.ofNat 64 i)).isNone)
    (hlive : ∀ x, x ∈ σ'.live ↔ x ∈ nb ∨ x ∈ σ.live ∨ x ∈ tableNew tb tb') (hnb : ∀ b ∈ nb, b ∉ σ.live)
    (htN : ∀ b ∈ tableNew tb tb', b ∉ σ.live) (hstep : TableStep tb tb') :
    c.E.Next c.threads σ σ' (c.virt d) (c.virt d') (lv ++ tableNew c.tb0 tb)
      (lv ++ nb ++ tableNew c.tb0 tb') := by
  have hOk := so.pool
  rw [hE] at hOk
  have hok : RunOk off σ d c.threads := hOk.2
  have hR : ∀ {q}, RunReads off σ d q → c.E.reads σ (c.virt d) q := fun {q} hq ↦ by rw [hE]; exact hq
  have hfresh : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone :=
    fun b hb hn q hq ↦ by
      obtain ⟨hi, he⟩ := eq_add_of_inRange hq
      have h := hnew b hb hn _ hi
      rwa [he] at h
  have htls : TlsScratch σ c.threads σ.tls off lines d := hu.ready.1.2.2.2.1
  -- a byte the environment reads that is none of the pool's, and that no worker's start writes, keeps its value
  have keep : ∀ q, RunReads off σ d q → ¬ LateMem σ c.threads σ.tls q → ¬ PoolMem p wp c.threads d q →
      d'.get? q = d.get? q := fun q hq hlt hb ↦ hso q fun hx ↦ by
    obtain ⟨r1, r2, r3⟩ := so.reads q (hR hq)
    rcases hx with h | h | ⟨b, h, hin⟩ | h | (h | h | ⟨i, -, hi, h⟩) | h
    · exact r1 h
    · exact r2 (scratchRet_of_scratch h)
    · exact so.not_reads h q (hR hq) hin
    · rcases tableMem_split hstep h with h | ⟨x, h, hin⟩
      · exact so.tabReads q (hR hq) h
      · exact (hfresh x ((hlive x).mpr (.inr (.inr h))) (htN x h) q hin).elim r1 (isSome_isNone r3)
    · exact hb h
    · exact hlt h
    · exact hb ⟨hT, .inr (.inl (inRange_entry hi h))⟩
    · exact isSome_isNone r3 h
  have fixK : ∀ q, DispFix off σ q → ¬ LateMem σ c.threads σ.tls q → d'.get? q = d.get? q := fun q hq hlt ↦
    keep q (.inl hq) hlt fun h ↦ by
      obtain ⟨b, hn, hin⟩ := poolMem_needs (σ := σ) h
      exact hu.fixOff hT q hq b hn hin
  -- no worker's start writes what a dispatch reads of the statics
  have fixLate : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨
      InRange (addrOf globalPanicCountLabel) 8 q ∨ InRange (itOf σ) 1 q ∨ InRange (cellOf σ) 8 q →
      ¬ LateMem σ c.threads σ.tls q := fun q hq hl ↦ by
    obtain ⟨-, -, h3, h4⟩ := hu.ready.2.2.1 hT q hl
    rcases hq with h | h | h | h | h
    · exact h3 (.inl h)
    · exact h3 (.inr (.inl h))
    · exact h4 h
    · obtain rfl := ProverX64V3Clmul.Runtime.eq_of_inRange_one h
      exact (hu.ready.2.2.2 hT).1 hl
    · exact h3 (.inr (.inr h))
  -- the new blocks
  have hnew' : ∀ b ∈ nb ++ tableNew tb tb', b ∈ σ'.live ∧ b ∉ σ.live := fun b hb ↦
    (List.mem_append.mp hb).elim (fun h ↦ ⟨(hlive b).mpr (.inl h), hnb b h⟩)
      fun h ↦ ⟨(hlive b).mpr (.inr (.inr h)), htN b h⟩
  have D : DispDone off c.threads σ σ' d d' p wp lines lines (nb ++ tableNew tb tb') :=
    { ok := hok
      up := hu
      T2 := hT
      apart := so.apart
      thr := hthr
      apart' := hla'
      tls := htls'
      lineSrc := fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩)
      live := fun b hb _ ↦ hlv b hb
      fresh := fun b hb hn q hq ↦ (hfresh b hb hn q hq).imp_right .inl
      own := fun q hq ↦ (hown q hq).imp_right .inl
      pool := hpool
      closed := hcl
      woken := hwk
      arr0 := harr0
      got := so.got
      fix := fun q hq ↦ fixK q (hq.imp (fun h ↦ Nat.lt_of_lt_of_le h (by decide)) (Or.imp
        (fun h ↦ Nat.lt_of_lt_of_le h (by decide)) (Or.imp_right (Or.imp_right .inl)))) (fixLate q hq)
      env := fun q hq ↦ keep q (env_reads hok.topo hT hq) (hu.env_pool hT hq).2 (hu.env_pool hT hq).1
      mapped := fun q hq ↦ hk q (hok.reads q hq).2.1
      nbLive := fun b hb ↦ ⟨(hnew' b hb).1, fun i hi e ↦ by
        have hpos : 0 < b.2 := (hla'.2.2 b (hnew' b hb).1).2.2.2.2.1
        refine (hnew' b hb).2 (e ▸ (htls i hi).2.1 (Nat.pos_of_ne_zero fun h0 ↦ ?_))
        rw [e] at hpos
        unfold lineBlock at hpos
        rw [h0, Nat.mul_zero] at hpos
        exact Nat.lt_irrefl _ hpos⟩
      nbNew := fun b hb hl ↦ absurd hl (hnew' b hb).2 }
  have hoff : ∀ b ∈ lv ++ tableNew c.tb0 tb, ¬ RunNeeds off σ d b := fun b hb hn ↦
    (so.next.off b hb).1 (by rw [hE]; exact hn)
  rw [hE]
  refine next_of_mem (runEnv_dispatch (m := c.virt d) (m' := c.virt d') D hOk.1
    (fun b hb ↦ so.live_of_new hb) hoff) fun b ↦ ?_
  have ht := mem_tableNew_trans (x := b) so.tabStep hstep
  simp only [List.mem_append]
  rw [← ht]
  tauto

end

#guard_axioms launch_env

end ProverX64V3Clmul.Execute.SegRun.Launch
