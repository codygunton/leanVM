module

public import ProverX64V3Clmul.Runtime.RealRun.Alloc
public import ProverX64V3Clmul.Runtime.RealRun.Regions
public import ProverX64V3Clmul.Runtime.RealRun.Pool
public import ProverX64V3Clmul.Pool.GPowers.Trampoline

/-!
# The `g_powers` job at `drain`'s entry: `JobAt`, `GPowersInv`, the worker-id cell

The pool's `drain(pool)` at RDI runs the job whose words are at `rdi + poolJob`; its environment is a chain of words read off the
memory (`gJobOf`): `data` the job's data word, `vt` its vtable, `e` the word at `data`, `v` the word at `e + 8` (the chunk view),
`base` the word at `v` and `n` the word at `v + 16`. The ghosts of the theorem are these.

- `jobAtB` (`jobAt_of`): `JobAt (reg m rdi) (gPowersJob data vt n) m.dmem`.
- `gPowersInvB` (`gPowersInv_of`): `GPowersInv data e v base n m.dmem`.
- `cellApartB` (`cellApart_of`): the eight bytes of `WORKER_ID`'s cell are none of the buffer's and none of what the trampoline reads.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (RegionsApart InRegions)
open ProverX64V3Clmul.Pool.GPowers (GPowersR)

@[expose] public section

/-- The word at `a`, as an address. -/
def wordAddr (s : Stop) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (wordVal s a 8)

/-- The job's ghosts, read off the memory from the pool at RDI: `data`, `vt`, `e`, `v`, `base`, `n`. -/
structure GJobView where
  data : BitVec 64
  vt : BitVec 64
  e : BitVec 64
  v : BitVec 64
  base : BitVec 64
  n : Nat

def gJobOf (s : Stop) : GJobView :=
  let data := wordAddr s (s.reg .rdi + BitVec.ofNat 64 poolJob)
  let vt := wordAddr s (s.reg .rdi + BitVec.ofNat 64 (poolJob + 8))
  let e := wordAddr s data
  let v := wordAddr s (e + 8#64)
  { data, vt, e, v, base := wordAddr s v, n := wordVal s (v + 16#64) 8 }

def gJobText (g : GJobView) : String :=
  s!"data {g.data.toNat}, vt {g.vt.toNat}, e {g.e.toNat}, v {g.v.toNat}, base {g.base.toNat}, n {g.n}"

/-- `JobAt (reg m rdi) (gPowersJob g.data g.vt g.n) m.dmem`. -/
def jobAtB [Kraken.Labels] (s : Stop) (g : GJobView) : Bool :=
  let p := s.reg .rdi
  decide (g.data ≠ 0) && wordAtB s (p + BitVec.ofNat 64 poolJob) 8 g.data.toNat &&
    wordAtB s (p + BitVec.ofNat 64 (poolJob + 8)) 8 g.vt.toNat &&
    wordAtB s (p + BitVec.ofNat 64 (poolJob + 16)) 8 ((g.n + 4096 - 1) / 4096) &&
    wordAtB s (g.vt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! gPowersTrampoline).toBitVec.toNat &&
    noWrapB g.vt (vtableCall + 8)

/-- `GPowersInv g.data g.e g.v g.base g.n m.dmem`. -/
def gPowersInvB [Kraken.Labels] (s : Stop) (g : GJobView) : Bool :=
  let ws := gPowersWords g.data g.e g.v
  wordAtB s g.data 8 g.e.toNat && wordAtB s (g.e + 8#64) 8 g.v.toNat && wordAtB s g.v 8 g.base.toNat &&
    wordAtB s (g.v + 8#64) 8 4096 && wordAtB s (g.v + 16#64) 8 g.n && decide (g.v.toNat + 24 ≤ 2 ^ 64) &&
    mappedAtB s g.base (8 * g.n) && decide (g.base.toNat + 8 * g.n < 2 ^ 64) &&
    wordAtB s (addrOf gPowersConst) 16 gPowersConstWord && decide ((addrOf gPowersConst).toNat % 16 = 0) &&
    ws.all (fun a ↦ noWrapB a 8) && regionsApartB (ws.map (·, 8)) [(g.base, 8 * g.n)] &&
    regionsApartB [(addrOf gPowersConst, 16)] [(g.base, 8 * g.n)]

/-- The cell's eight bytes are none of the buffer's and none of the trampoline's reads. -/
def cellApartB [Kraken.Labels] (cell : BitVec 64) (g : GJobView) : Bool :=
  regionsApartB [(cell, 8)] ((g.base, 8 * g.n) :: (gPowersWords g.data g.e g.v).map (·, 8) ++ [(addrOf gPowersConst, 16)])

end

public section

theorem jobAt_of [Kraken.Labels] {s : Stop} {g : GJobView} (h : jobAtB s g = true) :
    JobAt (reg s.data .rdi) (gPowersJob g.data g.vt g.n) s.data.dmem := by
  simp only [jobAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  rw [Stop.reg_data]
  exact ⟨h0, wordAt_of h1, wordAt_of h2, wordAt_of h3, ⟨wordAt_of h4, noWrap_of h5⟩⟩

theorem gPowersInv_of [Kraken.Labels] {s : Stop} {g : GJobView} (h : gPowersInvB s g = true) :
    GPowersInv g.data g.e g.v g.base g.n s.data.dmem := by
  simp only [gPowersInvB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩, l1⟩, m1⟩, l2⟩, w6⟩, hm⟩, hnw⟩, hap⟩, hcap⟩ := h
  refine ⟨wordAt_of w1, wordAt_of w2, wordAt_of w3, wordAt_of w4, wordAt_of w5, l1, mappedAt_of m1, l2,
    wordAt_of w6, hm, fun a ha ↦ ⟨by have := noWrap_of (hnw a ha); unfold NoWrap at this; exact this, fun i hi hin ↦ ?_⟩,
    fun i hi hin ↦ ?_⟩
  · exact regionsApart_of hap _ ⟨(a, 8), List.mem_map.mpr ⟨a, ha, rfl⟩, inRange_add (by omega) hi⟩ ⟨(g.base, 8 * g.n), List.mem_singleton_self _, hin⟩
  · exact regionsApart_of hcap _ ⟨(addrOf gPowersConst, 16), List.mem_singleton_self _, inRange_add (by omega) hi⟩
      ⟨(g.base, 8 * g.n), List.mem_singleton_self _, hin⟩

theorem cellApart_of [Kraken.Labels] {cell : BitVec 64} {g : GJobView} (h : cellApartB cell g = true) :
    ∀ i < 8, ¬ InRange g.base (8 * g.n) (cell + BitVec.ofNat 64 i) ∧ ¬ GPowersR g.data g.e g.v (cell + BitVec.ofNat 64 i) := by
  intro i hi
  have hc : InRegions [(cell, 8)] (cell + BitVec.ofNat 64 i) := ⟨(cell, 8), List.mem_singleton_self _, inRange_add (by omega) hi⟩
  have hr := regionsApart_of h _ hc
  refine ⟨fun hin ↦ hr ⟨(g.base, 8 * g.n), List.mem_cons_self .., hin⟩, ?_⟩
  rintro (⟨a, ha, hin⟩ | hin)
  · exact hr ⟨(a, 8), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩)), hin⟩
  · exact hr ⟨(addrOf gPowersConst, 16), List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), hin⟩

end

end ProverX64V3Clmul.Runtime.RealRun
