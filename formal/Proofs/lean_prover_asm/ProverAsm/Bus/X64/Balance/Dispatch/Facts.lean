module

public import ProverAsm.Bus.X64.Balance.Infeasible
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
public import ProverX64V3Clmul.Runtime.Join

/-!
# `prove_balance`'s dispatch: what the pool's state gives its walks

The dispatch's walks (`Dispatch.Walks`, 2457 to 2587) stop at its slow paths (`LeafB.wordIs`: a `Once` not
done, a lock taken, a lock's wake) and at a panicking guard (`LeafB.panicked`). Each is ruled out by a word of
the state, read through the region the cut gives it (`Dispatch.Cuts`: `TOPOLOGY`, `POOL` and
`GLOBAL_PANIC_COUNT` at their labels, the pool at R15):

| leaf | word | from |
| --- | --- | --- |
| 2459, `.wordIs 7 16 4 0` | `TOPOLOGY`'s `Once` | `TopologyAt` (`topo_once`) |
| 2466, `.wordIs 9 8 4 0` | `POOL`'s `Once` | `PoolAt` (`pool_once`) |
| 2478, `.wordIs 8 536 4 0` | the dispatch lock, free | `PoolAt` (`pool_lock`) |
| 2517, 2527, `.wordIs 8 544 4 0` | the panic lock, free | `JoinAt` (`join_panicLock`) |
| 2557, `.wordIs 8 544 4 1` | the panic lock, taken by the join | the join's own write (`leaf_wordAt`) |
| 2569, `.wordIs 8 536 4 1` | the dispatch lock, taken | `JoinAt` (`join_lock`) |
| `.panicked k` | `GLOBAL_PANIC_COUNT` `0` | `NoPanic` (`leaf_noPanic`) |

`topo_threads` gives `num_threads()`, `TOPOLOGY`'s two counts summed, as the walk at 2466 computes it, for
`T < 2 ^ 32` (lane B's bound on `TopologyAt`, a hypothesis here until it lands in the statement).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Bus.X64.LayoutOf.DyingNext (load_word)

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- **A leaf at a slow path** does not happen while memory holds `v` in the `n`-byte word at `o` of region `k`. -/
theorem leaf_wordAt {A : Cut2} {lf : Leaf} {k o n v : Nat} (hn : n ≤ 8) (hv : v < 2 ^ (8 * n))
    (hw : WordAt env.mem0 (env.base k + BitVec.ofNat 64 o) n v) (h : leafOk A (.wordIs k o n v) lf = true)
    (hc : CondsOk env lf.conds) : False :=
  leaf_word (load_word hn hw hv) h hc

/-- **`TOPOLOGY`'s `Once`** (region `k` at `TOPOLOGY`) is done. -/
theorem topo_once {T : Nat} (ht : TopologyAt T env.mem0) {k : Nat} (hk : env.base k = addrOf topologyLabel) :
    WordAt env.mem0 (env.base k + BitVec.ofNat 64 16) 4 0 := by
  rw [hk]; exact TopologyAt.once ht

/-- **`POOL`'s `Once`** (region `k` at `POOL`) is done. -/
theorem pool_once {p wp : BitVec 64} {T : Nat} (hp : PoolAt p wp T env.mem0) {k : Nat}
    (hk : env.base k = addrOf poolLabel) : WordAt env.mem0 (env.base k + BitVec.ofNat 64 8) 4 0 := by
  rw [hk]; exact (PoolAt.static hp).2

/-- **The dispatch lock** (region `k` at the pool) is free before the dispatch. -/
theorem pool_lock {p wp : BitVec 64} {T : Nat} (hp : PoolAt p wp T env.mem0) {k : Nat} (hk : env.base k = p) :
    WordAt env.mem0 (env.base k + BitVec.ofNat 64 536) 4 0 := by
  rw [hk]; exact PoolAt.lock hp

/-- **The panic lock** (region `k` at the pool) is free at `drain`'s return. -/
theorem join_panicLock {p : BitVec 64} (hj : JoinAt p env.mem0) {k : Nat} (hk : env.base k = p) :
    WordAt env.mem0 (env.base k + BitVec.ofNat 64 544) 4 0 := by
  rw [hk]; exact hj.panicFutex

/-- **The dispatch lock** (region `k` at the pool) is taken, `1`, at `drain`'s return. -/
theorem join_lock {p : BitVec 64} (hj : JoinAt p env.mem0) {k : Nat} (hk : env.base k = p) :
    WordAt env.mem0 (env.base k + BitVec.ofNat 64 536) 4 1 := by
  rw [hk]; exact hj.lock

/-- **A leaf at a panicking guard** does not happen while no thread panics (region `k` at
`GLOBAL_PANIC_COUNT`). -/
theorem leaf_noPanic {A : Cut2} {lf : Leaf} {k : Nat} (h0 : NoPanic env.mem0)
    (hk : env.base k = addrOf globalPanicCountLabel) (h : leafOk A (.panicked k) lf = true)
    (hc : CondsOk env lf.conds) : False := by
  have hw : WordAt env.mem0 (env.base k + BitVec.ofNat 64 0) 8 0 := by rw [hk, BitVec.add_zero]; exact h0
  exact leaf_panicked (load_word (by decide) hw (by decide)) h hc

/-- **`num_threads()`**: `TOPOLOGY`'s two counts (region `k`) loaded and summed are `T`, for `T < 2 ^ 32`. -/
theorem topo_threads {T : Nat} (ht : TopologyAt T env.mem0) (hT : T < 2 ^ 32) {k : Nat}
    (hk : env.base k = addrOf topologyLabel) :
    (env.load k 0 8 + env.load k 8 8).toNat = T ∧ 1 ≤ T := by
  obtain ⟨perf, eff, h1, h2, rfl, h1T⟩ := TopologyAt.counts ht
  have l1 : env.load k 0 8 = BitVec.ofNat 64 perf :=
    load_word (by decide) (by rw [hk, BitVec.add_zero]; exact h1) (by omega)
  have l2 : env.load k 8 8 = BitVec.ofNat 64 eff := load_word (by decide) (by rw [hk]; exact h2) (by omega)
  refine ⟨?_, h1T⟩
  rw [l1, l2, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end

end

end ProverAsm.Bus.X64.Balance
