module

public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverX64V3Clmul.Runtime.DispKit.InitSite

/-!
# The pool's environment while `POOL` is not set up (x86-64)

`setupEnv`: the instance of `DispatchEnv` for a run whose dispatches so far ran inline. Its `Ok` is `TOPOLOGY`'s
counts and the state before the setups (`SetupAt`), so `DispatchEnv.keep` carries that state from the end of
`Plan::new`'s dispatch (`AtDoneU.setupAt`) through `execute_once`'s steps and `segments::run`'s cuts (`Sofar.pool`) to
the segments' dispatch (`Launch.headInvU_launch`).

It covers a run with one thread as a whole (the pool is never set up), and a run with more threads up to the dispatch
that sets the pool up. After that dispatch `Ok` is false: the environment of a whole run with two threads or more is
the disjunction with the ready pool's, whose instance is open (`PoolSite`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

/-- The heap block `b` of the scratch at `sc` in memory `d`: its lines' buffer, if it holds a line. -/
def LineNeeds (sc : BitVec 64) (d : DataMem) (b : BitVec 64 × Nat) : Prop :=
  ∃ line : BitVec 64 × Nat, WordAt d (sc + 8#64) 8 line.2 ∧ WordAt d (sc + 16#64) 8 line.1.toNat ∧ 0 < line.2 ∧
    b = lineBlock line

end

public section

/-- The scratch's words name one line. -/
theorem line_unique {sc : BitVec 64} {d : DataMem} {l l' : BitVec 64 × Nat} (h1 : WordAt d (sc + 8#64) 8 l.2)
    (h2 : WordAt d (sc + 16#64) 8 l.1.toNat) (h1' : WordAt d (sc + 8#64) 8 l'.2)
    (h2' : WordAt d (sc + 16#64) 8 l'.1.toNat) : l = l' :=
  Prod.ext (BitVec.eq_of_toNat_eq (h2.2.symm.trans h2'.2)) (h1.2.symm.trans h1'.2)

variable [Kraken.Labels] {it cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}

/-- The scratch's block is fixed by the scratch's bytes. -/
theorem lineNeeds_frame {d d' : DataMem} {b : BitVec 64 × Nat}
    (hag : ∀ q, SetupBytes it cell (scratchCell (tbs 0) off) q → d'.get? q = d.get? q)
    (h : LineNeeds (scratchCell (tbs 0) off) d' b) : LineNeeds (scratchCell (tbs 0) off) d b := by
  obtain ⟨line, h1, h2, hp, e⟩ := h
  have key : ∀ {o v : Nat}, o + 8 ≤ scratchCellBytes →
      WordAt d' (scratchCell (tbs 0) off + BitVec.ofNat 64 o) 8 v →
      WordAt d (scratchCell (tbs 0) off + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    hw.of_agree fun i hi ↦ by
      rw [add_add_ofNat]
      exact (hag _ (.inr (inRange_of_lt _ (by omega)))).symm
  exact ⟨line, key (o := 8) (by decide) h1, key (o := 16) (by decide) h2, hp, e⟩

/-- The state's scratch line, if it holds one, is the block the scratch's words name. -/
theorem lineNeeds_of_setup {σ : RtState} {line : BitVec 64 × Nat} {d : DataMem}
    (h : SetupAt σ it cell tbs off line d) (hp : 0 < line.2) :
    LineNeeds (scratchCell (tbs 0) off) d (lineBlock line) := by
  obtain ⟨⟨-, h1, h2, -⟩, -⟩ := h.tls 0 Nat.zero_lt_one
  exact ⟨line, h1, h2, hp, rfl⟩

/-- A byte the setups read is data memory and not the runtime's. -/
theorem setup_not_fresh {σ : RtState} {line : BitVec 64 × Nat} {d : DataMem} (h : SetupAt σ it cell tbs off line d)
    {q : BitVec 64} (hq : SetupBytes it cell (scratchCell (tbs 0) off) q) (hf : σ.own q ∨ (d.get? q).isNone) : False :=
  hf.elim (h.own q hq) (not_isNone_of_isSome (h.mapped hq))

end

@[expose] public section

variable [Kraken.Labels]

/-- **The pool's environment before the setups**: `TOPOLOGY` with `T` threads and `SetupAt`; a dispatch that runs
inline writes `IN_TASK` and the dispatcher's scratch. -/
def setupEnv (it cell : BitVec 64) (tbs : Nat → BitVec 64) (off : Nat) : DispatchEnv where
  Ok σ m T := TopologyAt T m.dmem ∧ ∃ line, SetupAt σ it cell tbs off line m.dmem
  writes m q := q = it ∨ InRange (scratchCell (tbs 0) off) scratchCellBytes q ∨
    ∃ b, LineNeeds (scratchCell (tbs 0) off) m.dmem b ∧ InRange b.1 b.2 q
  reads _ q := SetupBytes it cell (scratchCell (tbs 0) off) q
  needs m b := LineNeeds (scratchCell (tbs 0) off) m.dmem b
  fresh_ok b := ∀ q, SetupBytes it cell (scratchCell (tbs 0) off) q → ¬ InRange b.1 b.2 q
  one_le := fun _ _ _ ⟨ht, _⟩ ↦ by
    obtain ⟨_, _, -, -, -, -, h1⟩ := ht
    exact h1
  keep := fun _ _ _ _ _ ⟨ht, line, hs⟩ hk hag hn hf ho _ ↦
    ⟨ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun _ hi ↦
      hag _ (.inl (.inl (inRange_of_lt _ (Nat.lt_of_lt_of_le hi (by decide))))),
      line, hs.keep hk hag (fun hp hl ↦ hn _ hl (lineNeeds_of_setup hs hp)) hf
        fun q hq hx ↦ setup_not_fresh hs hq (ho q hq hx)⟩
  reads_frame := fun _ _ _ _ ↦ Iff.rfl
  fresh_ok_of := fun _ _ _ _ ⟨_, _, hs⟩ _ _ hb q hq hin ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    exact setup_not_fresh hs hq (hb j hj)
  writes_frame := fun _ _ hag _ hq ↦ hq.imp id fun h ↦ h.imp id fun ⟨b, hb, hin⟩ ↦
    ⟨b, lineNeeds_frame hag hb, hin⟩
  needs_frame := fun _ _ _ hag h ↦ lineNeeds_frame hag h
  not_needs := fun _ _ _ _ ⟨_, line, hs⟩ hla hb hby ⟨line', h1, h2, hp, e⟩ ↦ by
    obtain ⟨⟨-, g1, g2, -⟩, hll, -⟩ := hs.tls 0 Nat.zero_lt_one
    obtain rfl : line = line' := line_unique g1 g2 h1 h2
    subst e
    have hl := hll hp
    exact (hby 0 hb).elim (hla.1 _ hl 0 hb) (not_isNone_of_isSome ((hla.2.2 _ hl).1 0 hb))
  reads_own := fun _ _ _ q ⟨_, _, hs⟩ hq ↦ ⟨hs.own q hq, hs.mapped hq⟩
  topo := fun _ _ _ h ↦ h.1
  topoReads := fun _ _ _ _ _ hi ↦ .inl (.inl (inRange_of_lt _ (Nat.lt_of_lt_of_le hi (by decide))))

end

#guard_axioms setupEnv

end ProverX64V3Clmul.Execute.ExecOnce
