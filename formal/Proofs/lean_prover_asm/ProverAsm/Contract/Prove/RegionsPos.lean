module

public import ProverAsm.Contract.Bus.Balance
import ProverAsm.Heavy

/-!
# No region of a call that `prove_execution` makes is empty

`ProveStatics.ro` and `ProveStatics.tableCall` ask that each writable region of a call holds a byte (`hpos`), because
`RegionsRo` places a region of no byte too. Here is `hpos` for each callee's first list, from that callee's own clauses
and `LiveMapped` (a live block holds a byte): `products_pos`, `balance_pos`, `table_pos`, `commit_pos`, `ood_pos`.

Three facts are the caller's: the bus's point is not empty and each table of the sumcheck has a product (`table_pos`;
producers: `proveBalance_point` and `tableInputs_prods`, `Bus/X64/Balance/NonEmpty.lean`), and the layout has a count
block (`balance_pos`; `layoutOf` appends one for each of its constant count columns).
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Compile ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus.Balance

public section

variable {σ : RtState} {d : DataMem}

/-- A live block holds a byte. -/
theorem live_pos (hl : LiveMapped σ d) {b : BitVec 64 × Nat} (h : b ∈ σ.live) : 0 < b.2 :=
  (hl b h).2.2.2.2.1

variable [Kraken.Labels]

/-- **The `ProverState` and its blocks.** -/
theorem ps_pos (hl : LiveMapped σ d) {ps : BitVec 64} {t : PsArgs} (h : PsPre σ ps t d) :
    ∀ r ∈ t.regions ps, 0 < r.2 := by
  obtain ⟨⟨-, hp, -, ho, hlen, hs, -⟩, -⟩ := h
  intro r hr
  rw [PsArgs.regions, List.mem_cons] at hr
  rcases hr with rfl | hr
  · exact Nat.succ_pos _
  rw [TranscriptTier.PsHeap.blocks, List.mem_append, List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · exact live_pos hl (hp.2.1 r hr).1
  · exact live_pos hl (ho r hr).1
  · obtain ⟨s, hsm, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hsm
    exact live_pos hl ((hs i (by rw [← hlen]; exact hi) hi).2.1 r hr).1

variable {m : MachineData} {x : BitVec 64}

/-- **`prove_products_with`'s writable regions** (`ProductsPre`), `x` the address of `IN_TASK`'s byte. -/
theorem products_pos {a : ProductsArgs} (hl : LiveMapped σ m.dmem) (htk : ∀ b ∈ a.taken, b ∈ σ.live)
    (hps : PsPre σ (reg m .rdx) a.ps m.dmem) : ∀ r ∈ a.regions m ++ [(x, 1)], 0 < r.2 := by
  intro r hr
  simp only [ProductsArgs.regions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((rfl | rfl) | hr) | hr) | rfl
  · exact Nat.succ_pos _
  · exact Nat.succ_pos _
  · exact ps_pos hl hps r hr
  · exact live_pos hl (htk r hr)
  · exact Nat.succ_pos _

/-- **`table_sumcheck::prove`'s writable regions** (`TablePre`), from its clause on the tables. -/
theorem table_pos {a : TableArgs} (hl : LiveMapped σ m.dmem) (hps : PsPre σ (reg m .r8) a.ps m.dmem)
    (ht : ∀ t ∈ a.ts, t.tau ≤ 61 ∧ t.coeffs.length = t.cols.length ∧ (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧
      ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length)
    (hz : a.zeta ≠ []) (hprod : ∀ t ∈ a.ts, t.prods ≠ []) : ∀ r ∈ a.regions m ++ [(x, 1)], 0 < r.2 := by
  intro r hr
  simp only [TableArgs.regions, TableArgs.written, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (((rfl | hr) | (rfl | rfl)) | hr) | rfl
  · exact Nat.succ_pos _
  · exact ps_pos hl hps r hr
  · exact Nat.succ_pos _
  · exact Nat.mul_pos (Nat.succ_pos _) (List.length_pos_iff.mpr hz)
  · obtain ⟨⟨b, t⟩, hbt, hr⟩ := List.mem_flatMap.mp hr
    have htm : t ∈ a.ts := (List.of_mem_zip hbt).2
    obtain ⟨-, hlen, hcol, hp⟩ := ht t htm
    obtain ⟨p, hpm⟩ := List.exists_mem_of_ne_nil _ (hprod t htm)
    have hc : 0 < t.coeffs.length := Nat.zero_lt_of_lt (hp p hpm).1
    simp only [TableInputBufs.regions, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | rfl | rfl | ⟨⟨q, c⟩, hcm, rfl⟩
    · exact Nat.mul_pos (Nat.succ_pos _) hc
    · exact Nat.mul_pos (Nat.succ_pos _) (List.length_pos_of_mem hpm)
    · exact Nat.mul_pos (Nat.succ_pos _) (hlen ▸ hc)
    · refine Nat.mul_pos (Nat.succ_pos _) ?_
      rw [hcol c (List.of_mem_zip hcm).2]
      exact Nat.two_pow_pos _
  · exact Nat.succ_pos _

omit [Kraken.Labels] in
/-- **`commit_keeping`'s writable regions** (`CommitPre`), from its clause on the message's length. -/
theorem commit_pos {loc : CommitLoc} {msg : List K} {e : Nat}
    (h : ∃ nLanes, msg.length = nLanes * 2 ^ e ∧ 1 ≤ nLanes ∧ nLanes ≤ 64) :
    ∀ r ∈ (loc.msg m, 8 * msg.length) :: loc.results m ++ [(x, 1)], 0 < r.2 := by
  obtain ⟨n, hn, h1, -⟩ := h
  intro r hr
  simp only [CommitLoc.results, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl
  · refine Nat.mul_pos (Nat.succ_pos _) ?_
    rw [hn]
    exact Nat.mul_pos h1 (Nat.two_pow_pos _)
  all_goals exact Nat.succ_pos _

omit [Kraken.Labels] in
/-- **`ood_sample`'s writable regions**, as rc14's `OodPre` lists them (its read-only data apart). -/
theorem ood_pos {loc : OodLoc} {buf : BitVec 64} {cap0 n : Nat} (hl : LiveMapped σ m.dmem)
    (hbuf : (buf, cap0) ∈ σ.live) (hn : 1 ≤ n) :
    ∀ r ∈ loc.regions m buf cap0 n ++ [(x, 1)], 0 < r.2 := by
  intro r hr
  simp only [OodLoc.regions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl) | rfl
  · exact Nat.succ_pos _
  · exact live_pos hl hbuf
  · exact Nat.mul_pos (Nat.succ_pos _) hn
  · exact Nat.succ_pos _
  · exact Nat.succ_pos _

/-- **`prove_balance`'s first list of regions** (`BalancePre`), `ps` the `ProverState`. -/
theorem balance_pos {a : BalanceArgs} {ps : BitVec 64} (hl : LiveMapped σ m.dmem) (hps : PsPre σ ps a.ps m.dmem)
    (hcount : a.L.count ≠ []) :
    ∀ r ∈ balanceArgs m ++ ((reg m .rdi, 120) :: a.ps.regions ps) ++ balanceBlocks m a ++ [(x, 1)], 0 < r.2 := by
  intro r hr
  simp only [balanceArgs, balanceBlocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((rfl | rfl | hr) | (rfl | rfl | rfl)) | rfl
  · exact Nat.succ_pos _
  · exact Nat.succ_pos _
  · exact ps_pos hl hps r hr
  · exact Nat.mul_pos (Nat.succ_pos _) (List.length_pos_iff.mpr (List.cons_ne_nil _ _))
  · exact Nat.mul_pos (Nat.succ_pos _) (List.length_pos_iff.mpr (List.cons_ne_nil _ _))
  · refine Nat.mul_pos (Nat.succ_pos _) ?_
    change 0 < (a.L.count.map _).length
    rw [List.length_map]
    exact List.length_pos_iff.mpr hcount
  · exact Nat.succ_pos _

#guard_axioms products_pos
#guard_axioms table_pos
#guard_axioms commit_pos
#guard_axioms ood_pos
#guard_axioms balance_pos

end

end ProverAsm.Contract.Prove
