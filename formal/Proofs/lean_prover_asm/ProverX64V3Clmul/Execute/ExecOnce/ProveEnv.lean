module

public import ProverX64V3Clmul.Execute.ExecOnce.Contract
public import ProverAsm.Contract.Prove.EnvFrame

/-!
# `cpu::prove`'s environment as `segments::run`'s pool environment

`proveDispatchEnv T pool wp cell tb sc` is the `DispatchEnv` (`ExecOnce/Contract.lean`) that
`execute_once` gives `segments::run` from `cpu::prove`'s environment (`ProveState`,
`Contract/Prove/Env.lean`), the workers' blocks of thread-local storage and `SCRATCH`'s offset
those of `sc`:

* `Ok σ m T'`: `T'` is `T`, `ProveState` holds at `m` for scratches with `sc`'s blocks and offset
  and some lines, and the runtime owns none of the bytes it reads;
* `reads`: the bytes `ProveState` reads (`ProveStateReads`, which do not depend on the lines);
* `writes`: the pool's memory and the workers' scratches, their lines as the `SCRATCH` cells hold
  them (`lineAt`);
* `needs m b`: a block holding a byte `Ok` reads, or a worker's lines (`lineAt`);
* `fresh_ok b`: apart from the read-only data (`proveRo`).

The laws are `ProveState`'s frame lemmas (`ProveState.frame`, `ProveStateReads.frame`,
`Contract/Prove/EnvFrame.lean`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove

@[expose] public section

/-- Worker `i`'s lines as its `SCRATCH` cell (block of thread-local storage `tbs i`, offset `off`)
holds them in `d`: the buffer at `16`, the capacity at `8`. -/
def lineAt (d : DataMem) (tbs : Nat → BitVec 64) (off i : Nat) : BitVec 64 × Nat :=
  (BitVec.ofNat 64 (wordOf d (scratchCell (tbs i) off + 16#64) 8),
    wordOf d (scratchCell (tbs i) off + 8#64) 8)

/-- A scratch's cell holds its lines. -/
theorem lineAt_of_scratchAt {d : DataMem} {tbs : Nat → BitVec 64} {off i : Nat}
    {line : BitVec 64 × Nat} (h : ScratchAt d (scratchCell (tbs i) off) line) :
    lineAt d tbs off i = line := by
  obtain ⟨-, h8, h16, -⟩ := h
  unfold lineAt
  rw [h8.2, h16.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem inR {a : BitVec 64} {n i : Nat} (h : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [ProverAsm.Bus.X64.LayoutTables.add_ofNat_sub]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

private theorem inR_off {a : BitVec 64} {n o i : Nat} (h : o + i < n) :
    InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inR h

/-- A byte in a range is the range's start plus an offset below its length. -/
private theorem of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) :
    ∃ i < n, a + BitVec.ofNat 64 i = q :=
  ⟨(q - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- Two addresses `i` apart. -/
private theorem addr_eq {a b : BitVec 64} {i : Nat} (h : a.toNat + i = b.toNat) : a + BitVec.ofNat 64 i = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, h, Nat.mod_eq_of_lt b.isLt]

variable [Kraken.Labels]

/-- Every table of `proveTables` has a byte. -/
theorem proveTables_pos : ∀ t ∈ proveTables, 0 < t.2.length := by
  unfold proveTables
  decide +kernel

/-- Every region of the read-only data has a byte. -/
theorem proveRo_pos : ∀ r ∈ proveRo, 0 < r.2 := by
  intro r hr
  unfold proveRo at hr
  simp only [List.mem_append] at hr
  rcases hr with ((((h | h) | h) | h) | h) | h
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    exact proveTables_pos t ht
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact Nat.succ_pos _
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact Nat.succ_pos _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
  · simp only [ProverAsm.Statement.Bus.X64.busShared, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact Nat.succ_pos _
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp h
    exact Nat.succ_pos _

/-- What `ProveState` reads depends on the scratches' blocks and offset only. -/
theorem ProveStateReads.sc_congr {T : Nat} {pool wp cell tb : BitVec 64} {sc sc' : Scratches}
    (htbs : sc'.tbs = sc.tbs) (hoff : sc'.off = sc.off) {d : DataMem} {q : BitVec 64} :
    ProveStateReads T pool wp cell tb sc' d q ↔ ProveStateReads T pool wp cell tb sc d q := by
  unfold ProveStateReads
  rw [htbs, hoff]

/-- `ProveState`'s workers' lines are those their cells hold. -/
theorem ProveState.lines {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    {m : MachineData} (h : ProveState σ T pool wp cell tb sc m) {i : Nat} (hi : i < T) :
    lineAt m.dmem sc.tbs sc.off i = sc.lines i :=
  lineAt_of_scratchAt ((h.2.1.2.2.2.1 i hi).1)

/-- `ProveState` maps every byte the environment reads. -/
theorem ProveState.mapped {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    {m : MachineData} (h : ProveState σ T pool wp cell tb sc m) :
    ∀ q, EnvReads T pool wp cell tb sc m.dmem q → (m.dmem.get? q).isSome :=
  h.2.2.2.2.2.2.2

/-- **`cpu::prove`'s environment as a pool environment**, on `T` threads, the pool at `pool` and
its workers at `wp`, the dispatcher's `WORKER_ID` at `cell` and block of thread-local storage at
`tb`, the workers' blocks and `SCRATCH`'s offset `sc`'s. -/
def proveDispatchEnv (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) : DispatchEnv where
  Ok σ m T' := T' = T ∧ ∃ sc' : Scratches, sc'.tbs = sc.tbs ∧ sc'.off = sc.off ∧
    ProveState σ T pool wp cell tb sc' m ∧ ∀ q, ProveStateReads T pool wp cell tb sc m.dmem q → ¬ σ.own q
  writes m p := PoolMem pool wp T m.dmem p ∨
    ∃ i < T, InScratch (scratchCell (sc.tbs i) sc.off) (lineAt m.dmem sc.tbs sc.off i) p
  reads m q := ProveStateReads T pool wp cell tb sc m.dmem q
  needs m b := (∃ q, ProveStateReads T pool wp cell tb sc m.dmem q ∧ InRange b.1 b.2 q) ∨
    ∃ i < T, b = lineBlock (lineAt m.dmem sc.tbs sc.off i)
  fresh_ok b := ∀ r ∈ proveRo, Apart r.1 r.2 b.1 b.2
  one_le := by
    rintro σ m T' ⟨hT, sc', -, -, h, -⟩
    exact hT ▸ ProveState.one_le h
  keep := by
    rintro σ σ' m m' T' ⟨hT, sc', h1, h2, hst, hno⟩ hk hag hneed hfresh hown hh
    have rd : ∀ {q}, ProveStateReads T pool wp cell tb sc' m.dmem q →
        ProveStateReads T pool wp cell tb sc m.dmem q := fun hq ↦ (ProveStateReads.sc_congr h1 h2).mp hq
    refine ⟨hT, sc', h1, h2, ProveState.frame hst hk (fun q hq ↦ hag q (rd hq)) (fun b hb hb' ↦ hneed b hb ?_)
      hfresh (fun q hq ↦ hown q (rd hq)) hh, fun q hq ho ↦ ?_⟩
    · rcases hb' with ⟨q, hq, hin⟩ | hb'
      · exact .inl ⟨q, rd hq, hin⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb'
        rw [List.mem_range] at hi
        refine .inr ⟨i, hi, ?_⟩
        rw [← h1, ← h2, ProveState.lines hst hi]
    · have hr := (ProveStateReads.frame hag q).mp hq
      rcases hown q hr ho with h | h
      · exact hno q hr h
      · have hs := (ProveState.mapped hst) q (.inl ((ProveStateReads.sc_congr h1 h2).mpr hr))
        rw [Option.isNone_iff_eq_none.mp h] at hs
        cases hs
  reads_frame m m' hag q := ProveStateReads.frame hag q
  fresh_ok_of := by
    rintro σ m T' b ⟨-, sc', -, -, hst, -⟩ hpos - hb r hr
    have hrs := hst.2.2.2.2.1 r hr
    have hrp := proveRo_pos r hr
    by_contra hap
    unfold Apart at hap
    rcases Nat.lt_or_ge b.1.toNat r.1.toNat with hlt | hge
    · -- the region's first byte is a byte of `b`
      have hj : r.1.toNat - b.1.toNat < b.2 := by omega
      have he := addr_eq (a := b.1) (b := r.1) (i := r.1.toNat - b.1.toNat) (by omega)
      have he0 : r.1 + BitVec.ofNat 64 0 = r.1 := by simp
      rcases hb _ hj with h | h
      · rw [he, ← he0] at h
        exact (hrs.2 0 hrp).1 h
      · have hm := hrs.1 0 hrp
        rw [he0, ← he, Option.isNone_iff_eq_none.mp h] at hm
        cases hm
    · -- `b`'s first byte is a byte of the region
      have hi : b.1.toNat - r.1.toNat < r.2 := by omega
      have he := addr_eq (a := r.1) (b := b.1) (i := b.1.toNat - r.1.toNat) (by omega)
      have he0 : b.1 + BitVec.ofNat 64 0 = b.1 := by simp
      rcases hb 0 hpos with h | h
      · rw [he0, ← he] at h
        exact (hrs.2 _ hi).1 h
      · have hm := hrs.1 _ hi
        rw [he, ← he0, Option.isNone_iff_eq_none.mp h] at hm
        cases hm
  needs_frame := by
    rintro m m' b hag (⟨q, hq, hin⟩ | ⟨i, hi, rfl⟩)
    · exact .inl ⟨q, (ProveStateReads.frame hag q).mp hq, hin⟩
    · refine .inr ⟨i, hi, ?_⟩
      have hc : ∀ {o : Nat}, o + 8 ≤ scratchCellBytes → ∀ j < 8,
          m'.dmem.get? (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
            m.dmem.get? (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
        fun ho j hj ↦ hag _ (.inl (.inr ⟨i, hi, inR_off (by omega)⟩))
      unfold lineAt
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ProverAsm.Runtime.wordOf_congr (hc (o := 16) (by decide)),
        ProverAsm.Runtime.wordOf_congr (hc (o := 8) (by decide))]
  not_needs := by
    rintro σ m T' b ⟨-, sc', h1, h2, hst, hno⟩ hla hpos hb (⟨q, hq, hin⟩ | ⟨i, hi, rfl⟩)
    · obtain ⟨j, hj, rfl⟩ := of_inRange hin
      have hs := (ProveState.mapped hst) _ (.inl ((ProveStateReads.sc_congr h1 h2).mpr hq))
      rcases hb j hj with h | h
      · exact hno _ hq h
      · rw [Option.isNone_iff_eq_none.mp h] at hs
        cases hs
    · rw [← h1, ← h2, ProveState.lines hst hi] at hb hpos
      have hlive : lineBlock (sc'.lines i) ∈ σ.live :=
        (hst.2.1.2.2.2.1 i hi).2.1 (Nat.pos_of_ne_zero fun h0 ↦ by simp [lineBlock, h0] at hpos)
      rcases hb 0 hpos with h | h
      · exact hla.1 _ hlive 0 hpos h
      · have hm := (hla.2.2 _ hlive).1 0 hpos
        rw [Option.isNone_iff_eq_none.mp h] at hm
        cases hm
  reads_own := by
    rintro σ m T' q ⟨-, sc', h1, h2, hst, hno⟩ hq
    exact ⟨hno q hq, (ProveState.mapped hst) q (.inl ((ProveStateReads.sc_congr h1 h2).mpr hq))⟩
  topo := by
    rintro σ m T' ⟨hT, sc', -, -, hst, -⟩
    exact hT ▸ ProveState.topo hst
  topoReads := by
    rintro σ m T' - i hi
    exact ProveStateReads.topo hi

end

end ProverX64V3Clmul.Execute.ExecOnce
