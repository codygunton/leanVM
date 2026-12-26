module

public import ProverAsm.Contract.Prove.Dispatch

/-!
# The pool from `execute_with` to `prove_execution`

`execute_with` may find `POOL` not set up, and may leave it so: a run on one thread never sets it up, and on more
threads only a dispatch of two tasks or more does. `prove_execution` starts from what it leaves (`PoolEnv.Held`):

- `PoolEnv.Held.ready_one`: on one thread `prove_execution`'s environment is there (`ProveState`), whether `POOL` is
  set up or not;
- `PoolEnv.Held.poolState`: on any number of threads its first dispatch finds one of the two states of `PoolState`;
- `PoolEnv.Next.trans`: `execute_with`'s two calls of `execute_once` (the rerun without segments) leave one pool, each
  of the two finding `POOL` set up or not (`PoolEnv.Next`).
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64

public section

variable [Kraken.Labels] {σ σ1 σ1' σ2 : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {m m1 m1' m2 : MachineData} {E E1 E2 : PoolEnv} {d : DataMem}

/-- `TOPOLOGY` names one number of threads. -/
theorem topologyAt_unique {T T' : Nat} (h : TopologyAt T d) (h' : TopologyAt T' d) : T = T' := by
  obtain ⟨p, e, hp, he, -, hT, -⟩ := h
  obtain ⟨p', e', hp', he', -, hT', -⟩ := h'
  rw [hT, hT', hp.2.symm.trans hp'.2, he.2.symm.trans he'.2]

/-- With one thread the environment with a pool reads what it reads without one. -/
theorem uninitReads_of_one {q : BitVec 64} (h : ProveStateReads 1 pool wp cell tb sc d q) :
    ProveUninitReads cell tb sc d q := by
  rcases h with ((h | h | h | h | h) | ⟨i, hi, h⟩) | h | h | h | h
  · exact absurd h.1 (by decide)
  · exact .inl (Nat.lt_of_lt_of_le h (by decide))
  · exact .inr (.inl (Nat.lt_of_lt_of_le h (by decide)))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl h))
  · obtain rfl : i = 0 := by omega
    exact .inr (.inr (.inr (.inr (.inr (.inl
      ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩)))))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))

/-- **With one thread a pool not set up gives `prove_execution`'s environment**, whatever `pool` and `wp` are. -/
theorem ProveStateUninit.proveState_one (h : ProveStateUninit σ T cell tb sc m) (ht : TopologyAt 1 m.dmem) :
    ProveState σ 1 pool wp cell tb sc m := by
  obtain ⟨htb, -, hfr, -, -, hin, hg, hro, hlive, hhole, hmap⟩ := h
  exact ⟨htb, PoolReady.of_fresh_one ht hfr, hin, hg,
    fun r hr ↦ ⟨(hro r hr).1, fun i hi ↦ ⟨(hro r hr).2 i hi, not_poolMem_one _⟩⟩, hlive, hhole,
    fun q hq ↦ hmap q (hq.elim uninitReads_of_one id)⟩

namespace PoolEnv

/-- **On one thread the pool held is ready**: `ProveState`, `prove_execution`'s, whether `POOL` is set up or not. -/
theorem Held.ready_one (h : E.Held σ d) (h1 : E.threads = 1) (hm : m.dmem = d) :
    E.T = 1 ∧ ProveState σ 1 E.pool E.wp E.cell E.tb E.sc m := by
  obtain ⟨ht, hs⟩ := h
  subst hm
  rw [h1] at ht
  rcases (hs m rfl).1 with ⟨-, he, hr, -⟩ | ⟨-, he, hu, -⟩
  · have he1 : E.T = 1 := he.trans h1
    rw [he1] at hr
    exact ⟨he1, hr⟩
  · exact ⟨he, hu.proveState_one ht⟩

/-- **The pool held is one a dispatch may find** (`PoolState`): ready with all the threads' workers, or, with two
threads or more, not set up. -/
theorem Held.poolState (h : E.Held σ d) (hm : m.dmem = d) :
    PoolState σ E.threads E.T E.pool E.wp E.cell E.sc d := by
  obtain ⟨ht, hs⟩ := id h
  rcases (hs m hm).1 with ⟨-, he, hr, -⟩ | ⟨-, he, hu, -⟩
  · have hr1 := hr.2.1
    rw [he, hm] at hr1
    exact .inl ⟨he, hr1⟩
  · obtain ⟨_, _, -, -, -, -, hT⟩ := id ht
    by_cases h2 : 2 ≤ E.threads
    · have hb : E.threads < 2 ^ 64 := by
        rcases hu.2.1 with hb | hf
        · exact hb.2
        · obtain ⟨_, _, -, -, h0, -⟩ := id ht
          rw [← hm] at h0
          exact absurd (hf.2.symm.trans h0.2) (by decide)
      exact .inr ⟨he, h2, hb, ht, hm ▸ hu.2.2.1⟩
    · have h1 : E.threads = 1 := by omega
      have hr1 := (h.ready_one h1 hm).2.2.1
      rw [hm] at hr1
      rw [h1, he]
      exact .inl ⟨rfl, hr1⟩

/-- **Two calls leave one pool**: a call from `E` at `m` that leaves `E1` in `m1`, the runtime at `σ1`, then a call from
`E1` at `m1'` that leaves `E2`. Between them the caller keeps the bytes a dispatch reads or writes (`hb`, `hw`, from its
writes to its own stack, `Bytes`' off it) and the data memory; it may give the runtime the first call's blocks `bl1`.
What the runtime then owns (`hown`), and what the second call may free (`hfd`: a buffer the first one handed out), was
at `m` a byte a dispatch writes, the runtime's, unmapped or in `Fd1`. -/
theorem Next.trans {Fd1 Fd2 : BitVec 64 → Prop} {bl1 bl2 : List (BitVec 64 × Nat)}
    (h1 : E.Next E1 Fd1 σ σ1 m m1 bl1) (h2 : E1.Next E2 Fd2 σ1' σ2 m1' m2 bl2)
    (ht : ∀ T, TopologyAt T m1.dmem → TopologyAt T m1'.dmem)
    (hb : ∀ p, E1.Bytes m1'.dmem p → E1.Bytes m1.dmem p) (hw : ∀ p, E1.Writes m1'.dmem p → E1.Writes m1.dmem p)
    (hk : ∀ p, (m1'.dmem.get? p).isNone → (m.dmem.get? p).isNone)
    (hown : ∀ p, σ1'.own p → E.Writes m.dmem p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ Fd1 p)
    (hfd : ∀ p, Fd2 p → E.Writes m.dmem p ∨ σ.own p ∨ (m.dmem.get? p).isNone ∨ Fd1 p) :
    E.Next E2 Fd1 σ σ2 m m2 bl2 := by
  obtain ⟨hT1, ⟨hc1, htb1, ho1⟩, hh1, hby1, hwr1, hle1, hsc1, hup1⟩ := h1
  obtain ⟨hT2, ⟨hc2, htb2, ho2⟩, hh2, hby2, hwr2, hle2, hsc2, hup2⟩ := h2
  refine ⟨fun T hT ↦ ?_, ⟨hc2.trans hc1, htb2.trans htb1, ho2.trans ho1⟩, hh2, fun p hp ↦ ?_, fun p hp ↦ ?_,
    Nat.le_trans hle1 hle2, fun i hi ↦ (hsc2 i (Nat.lt_of_lt_of_le hi hle1)).trans (hsc1 i hi), fun hu ↦
      ⟨(hup2 (hup1 hu).1).1, fun i h0 hi ↦
        ((hup2 (hup1 hu).1).2 i h0 (Nat.lt_of_lt_of_le hi hle1)).trans ((hup1 hu).2 i h0 hi)⟩⟩
  · rw [hT2 _ (ht _ hh1.1)]
    exact hT1 T hT
  · obtain ⟨hno, hbl, h⟩ := hby2 p hp
    refine ⟨hno, hbl, ?_⟩
    rcases h with h | h | h | h
    · exact (hby1 p (hb p h)).2.2
    · exact (hown p h).imp_left .inr
    · exact .inr (.inr (.inl (hk p h)))
    · exact (hfd p h).imp_left .inr
  · rcases hwr2 p hp with h | h | h | h
    · exact hwr1 p (hw p h)
    · exact hown p h
    · exact .inr (.inr (.inl (hk p h)))
    · exact hfd p h

end PoolEnv

end

#guard_axioms ProveStateUninit.proveState_one
#guard_axioms PoolEnv.Held.ready_one
#guard_axioms PoolEnv.Held.poolState
#guard_axioms PoolEnv.Next.trans

end ProverAsm.Contract.Prove
