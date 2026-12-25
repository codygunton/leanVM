module

public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Runtime.Ranges

/-!
# What `layout_of` reads of the image, at a callee

`LayoutOfImage.callee`: `LayoutOfImage` at `m` with `S` bytes of stack holds at `m'`, `n` bytes further down the
stack with `S' + n ≤ S` bytes, when `m'` has `m`'s bytes on `layoutOfImageRegions`, the runtime at `m'` owns only
what it owned at `m` or what was not data memory then, and the caller's areas are some of `m`'s. The fragment
that calls `layout_of` passes its own `LayoutOfImage` on with it, and `layout_of` its to `tables()`.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.LayoutTables (ConstsAt RefTableAt strRefs rsp_sub E_toBytes_length tablesAt_below
  valueColumnRodata)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets (PoolsAt poolWords labelAddr)

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- The `len` bytes from `a`, apart from `S + 8` bytes from `S` below RSP at `m`, are apart from `S' + 8` bytes from
`S'` below RSP at `m'`, `n` bytes further down with `S' + n ≤ S`. -/
theorem apart_below {a : BitVec 64} {len : Nat} {m m' : MachineData} {S S' n : Nat}
    (h : Apart a len (rspOf m - BitVec.ofNat 64 S) (S + 8)) (hS : S ≤ (rspOf m).toNat) (hn : S' + n ≤ S)
    (hrsp : rspOf m' = rspOf m - BitVec.ofNat 64 n) :
    Apart a len (rspOf m' - BitVec.ofNat 64 S') (S' + 8) := by
  have h1 : (rspOf m - BitVec.ofNat 64 n).toNat = (rspOf m).toNat - n := rsp_sub (by omega)
  unfold Apart at h ⊢
  rw [rsp_sub hS] at h
  rw [hrsp, rsp_sub (by omega), h1]
  omega

/-- A byte of a region of `layoutOfImageRegions`. -/
theorem inImage {a : BitVec 64} {len i : Nat} (hm : (a, len) ∈ layoutOfImageRegions) (hi : i < len) :
    InRegions layoutOfImageRegions (a + BitVec.ofNat 64 i) :=
  ⟨_, hm, Runtime.inRange_add hi⟩

theorem mem_tables {t : Label × List UInt8} (ht : t ∈ layoutOfRodata) :
    ((Kraken.label! t.1).toBitVec, t.2.length) ∈ layoutOfImageRegions :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ht)))

theorem mem_vtables {v : Label × Nat} (hv : v ∈ Statement.Build.X64.tableVtableSizes) :
    (addrOf v.1, v.2) ∈ layoutOfImageRegions :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map_of_mem (f := fun v ↦ (addrOf v.1, v.2)) hv)))

omit [Kraken.Labels] in
/-- Each of `tables()`' vtables is one of the five, 56 bytes. -/
theorem vt_mem : ∀ v ∈ Statement.Build.X64.tableVtables, (v.vtable, 56) ∈ Statement.Build.X64.tableVtableSizes := by
  decide

theorem mem_tail {r : BitVec 64 × Nat}
    (hr : r ∈ [(addrOf oneLabel, 24), (addrOf genLabel, 24), (addrOf keccakHeadLabel, 16 * keccakHeadNames.length),
      (addrOf jumpColumnsLabel, 16 * jumpColumnNames.length)]) :
    r ∈ layoutOfImageRegions :=
  List.mem_append_left _ (List.mem_append_right _ hr)

theorem mem_vc {t : Label × List UInt8} (ht : t ∈ valueColumnRodata) :
    ((Kraken.label! t.1).toBitVec, t.2.length) ∈ layoutOfImageRegions :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ht)))

theorem mem_refs {r : BitVec 64 × Nat}
    (hr : r ∈ [(addrOf derefColumnsLabel, 16 * derefColumnNames.length),
      (addrOf setColumnsLabel, 16 * setColumnNames.length), (addrOf arithColumnsLabel, 16 * arithColumnNames.length),
      (addrOf towerLanesLabel, 16 * towerLanesSlices.length)]) :
    r ∈ layoutOfImageRegions :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hr))

theorem mem_pools {p : Label × List Nat} (hp : p ∈ poolWords) :
    (labelAddr p.1, 8 * p.2.length) ∈ layoutOfImageRegions :=
  List.mem_append_right _ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun p : Label × List Nat ↦ (labelAddr p.1, 8 * p.2.length)) hp))

omit [Kraken.Labels] in
/-- A byte of words is data memory. -/
theorem usizesAt_isSome {d : DataMem} {a : BitVec 64} {ns : List Nat} (h : ProverAsm.Statement.Whir.UsizesAt d a ns)
    {i : Nat} (hi : i < 8 * ns.length) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have hb := (h.2 (i / 8) (by omega)).2 (i % 8) (by simp [NativeRustc.length_wordBytes]; omega)
  rw [off, NativeRustcX64.Sym.addr_add, show 8 * (i / 8) + i % 8 = i by omega] at hb
  rw [hb]
  rfl

/-- **`stack_offsets`' constant pools at a callee**, `n` bytes further down the stack with `S' + n ≤ S` bytes, their
bytes as at `m`, the runtime owning none of their bytes it did not own, the areas some of `m`'s. -/
theorem poolsAt_callee {σ σ' : RtState} {S S' n : Nat} {areas areas' : List (BitVec 64 × Nat)} {m m' : MachineData}
    (h : PoolsAt σ S areas m) (hS : S ≤ (rspOf m).toNat) (hn : S' + n ≤ S)
    (hrsp : rspOf m' = rspOf m - BitVec.ofNat 64 n)
    (hsame : ∀ p ∈ poolWords, ∀ i < 8 * p.2.length,
      m'.dmem.get? (labelAddr p.1 + BitVec.ofNat 64 i) = m.dmem.get? (labelAddr p.1 + BitVec.ofNat 64 i))
    (hown : ∀ p, (m.dmem.get? p).isSome → ¬ σ.own p → ¬ σ'.own p) (hareas : ∀ r ∈ areas', r ∈ areas) :
    PoolsAt σ' S' areas' m' := by
  obtain ⟨hp, hpw, hal⟩ := h
  refine ⟨fun p hpm => ?_, hpw, hal⟩
  obtain ⟨hu, ⟨hnw, hap⟩, har, hgot, hno⟩ := hp p hpm
  refine ⟨⟨hu.1, fun i hi => ⟨(hu.2 i hi).1, fun t ht => ?_⟩⟩,
    ⟨hnw, apart_below hap hS hn hrsp⟩, fun a ha => har a (hareas a ha), hgot,
    fun i hi => hown _ (usizesAt_isSome hu hi) (hno i hi)⟩
  have ht8 : t < 8 := by simpa [NativeRustc.length_wordBytes] using ht
  have he : off (labelAddr p.1) (8 * i) + BitVec.ofNat 64 t = labelAddr p.1 + BitVec.ofNat 64 (8 * i + t) := by
    rw [off, NativeRustcX64.Sym.addr_add]
  rw [he, hsame p hpm _ (by omega), ← he]
  exact (hu.2 i hi).2 t ht

/-- **A slice table at a callee**, `n` bytes further down the stack with `S' + n ≤ S` bytes, its bytes as at `m`, the
runtime owning none of its mapped bytes it did not own. -/
theorem refTable_callee {σ σ' : RtState} {S S' n : Nat} {m m' : MachineData} {l : Label} {refs : List (Label × Nat)}
    (hr : RefTableAt σ S l refs m) (hS : S ≤ (rspOf m).toNat) (hn : S' + n ≤ S)
    (hrsp : rspOf m' = rspOf m - BitVec.ofNat 64 n)
    (hsame : ∀ i < 16 * refs.length, m'.dmem.get? ((Kraken.label! l).toBitVec + BitVec.ofNat 64 i) =
      m.dmem.get? ((Kraken.label! l).toBitVec + BitVec.ofNat 64 i))
    (hown : ∀ p, (m.dmem.get? p).isSome → ¬ σ.own p → ¬ σ'.own p) :
    RefTableAt σ' S' l refs m' := by
  obtain ⟨⟨hmp, hnw, hap⟩, hal, hno, hws⟩ := hr
  have hb : ∀ o, o + 8 ≤ 16 * refs.length → ∀ i < 8,
      m'.dmem.get? (off (Kraken.label! l).toBitVec o + BitVec.ofNat 64 i) =
        m.dmem.get? (off (Kraken.label! l).toBitVec o + BitVec.ofNat 64 i) := fun o ho i hi => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hsame _ (by omega)
  refine ⟨⟨fun i hi => by rw [hsame i hi]; exact hmp i hi, hnw, ?_⟩, hal,
    fun i hi => hown _ (hmp i hi) (hno i hi), fun i hi => ?_⟩
  · unfold Statement.stackOf at hap ⊢
    exact apart_below hap hS hn hrsp
  · obtain ⟨⟨hlt1, hb1⟩, ⟨hlt2, hb2⟩⟩ := hws i hi
    exact ⟨⟨hlt1, fun j hj => (hb _ (by omega) j (by simpa [NativeRustc.length_wordBytes] using hj)).trans (hb1 j hj)⟩,
      ⟨hlt2, fun j hj => (hb _ (by omega) j (by simpa [NativeRustc.length_wordBytes] using hj)).trans (hb2 j hj)⟩⟩

/-- **`LayoutOfImage` at a callee**, `n` bytes further down the stack with `S' + n ≤ S` bytes: the image's bytes
as at `m`, the runtime owning only what it owned or what was not data memory at `m`, the areas some of `m`'s. -/
theorem LayoutOfImage.callee {σ σ' : RtState} {S S' n : Nat} {areas areas' : List (BitVec 64 × Nat)}
    {m m' : MachineData} (h : LayoutOfImage σ S areas m) (hS : S ≤ (rspOf m).toNat) (hn : S' + n ≤ S)
    (hrsp : rspOf m' = rspOf m - BitVec.ofNat 64 n)
    (hsame : ∀ p, InRegions layoutOfImageRegions p → m'.dmem.get? p = m.dmem.get? p)
    (hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) (hareas : ∀ r ∈ areas', r ∈ areas) :
    LayoutOfImage σ' S' areas' m' := by
  obtain ⟨htab, hnot, hcon, hkh, hjc, hvt, hvo, hvc, hvcn, helf, hdr, hst, har, htl, hkhb, hpools⟩ := h
  -- a byte of the image mapped at `m` is none of the runtime's at `m'`
  have hown' : ∀ p, (m.dmem.get? p).isSome → ¬ σ.own p → ¬ σ'.own p := fun p hs hno ho =>
    (hown p ho).elim hno fun hu => by rw [Option.isNone_iff_eq_none.mp hu] at hs; cases hs
  have hmapT : ∀ t ∈ layoutOfRodata, ∀ i < t.2.length,
      (m.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)).isSome := fun t ht i hi =>
    (htab t ht).2.1 i hi
  refine ⟨tablesAt_below htab hS hn hrsp fun t ht i hi => hsame _ (inImage (mem_tables ht) hi),
    fun t ht i hi => hown' _ (hmapT t ht i hi) (hnot t ht i hi), ?_, ?_, ?_, ?_, ?_,
    tablesAt_below hvc hS hn hrsp fun t ht i hi => hsame _ (inImage (mem_vc ht) hi),
    fun t ht i hi => hown' _ ((hvc t ht).2.1 i hi) (hvcn t ht i hi), helf,
    refTable_callee hdr hS hn hrsp (fun i hi => hsame _ (inImage (mem_refs List.mem_cons_self)
      (by simpa [strRefs] using hi))) hown',
    refTable_callee hst hS hn hrsp (fun i hi => hsame _ (inImage (mem_refs (List.mem_cons_of_mem _
      List.mem_cons_self)) (by simpa [strRefs] using hi))) hown',
    refTable_callee har hS hn hrsp (fun i hi => hsame _ (inImage (mem_refs (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))) (by simpa [strRefs] using hi))) hown',
    refTable_callee htl hS hn hrsp (fun i hi => hsame _ (inImage (mem_refs (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (by simpa using hi))) hown',
    hkhb, poolsAt_callee hpools hS hn hrsp (fun p hp i hi => hsame _ (inImage (mem_pools hp) hi)) hown' hareas⟩
  · -- `tables()`' constants
    intro c hc
    obtain ⟨⟨hnw, hby⟩, hoff, hap, hno⟩ := hcon c hc
    have hm : ((Kraken.Labels.label! c.1).toBitVec, 24) ∈ layoutOfImageRegions := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact mem_tail List.mem_cons_self
      · exact mem_tail (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨⟨hnw, fun i hi => (hsame _ (inImage hm (by simpa [E_toBytes_length] using hi))).trans (hby i hi)⟩,
      ⟨hoff.1, apart_below hoff.2 hS hn hrsp⟩, fun r hr => hap r (hareas r hr), fun i hi => ?_⟩
    have hs : (m.dmem.get? ((Kraken.Labels.label! c.1).toBitVec + BitVec.ofNat 64 i)).isSome := by
      rw [hby i (by simp [E_toBytes_length]; exact hi)]; rfl
    exact hown' _ hs (hno i hi)
  · -- `KECCAK_HEAD`'s slice table
    refine refTable_callee hkh hS hn hrsp (fun i hi => hsame _ (inImage (mem_tail
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (by simpa [strRefs] using hi))) hown'
  · -- the `JUMP` columns' slice table
    refine refTable_callee hjc hS hn hrsp (fun i hi => hsame _ (inImage (mem_tail (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (by simpa [strRefs] using hi))) hown'
  · -- the vtables' `count_columns` slots
    intro v hv
    obtain ⟨⟨hmp, hw⟩, hnw⟩ := hvt v hv
    have hvs : (addrOf v.vtable, 56) ∈ layoutOfImageRegions := mem_vtables (v := (v.vtable, 56)) (vt_mem v hv)
    have hb : ∀ i < 8, m'.dmem.get? (addrOf v.vtable + BitVec.ofNat 64 Statement.Build.X64.tableCountColumns +
        BitVec.ofNat 64 i) = m.dmem.get? (addrOf v.vtable + BitVec.ofNat 64 Statement.Build.X64.tableCountColumns +
        BitVec.ofNat 64 i) := fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsame _ (inImage hvs (by simp [Statement.Build.X64.tableCountColumns]; omega))
    exact ⟨WordAt.of_agree ⟨hmp, hw⟩ hb, hnw⟩
  · -- the vtables: data memory, off the stack, none of the runtime's
    intro v hv
    obtain ⟨hmp, hoff, hno⟩ := hvo v hv
    have hm := mem_vtables hv
    exact ⟨fun i hi => by rw [hsame _ (inImage hm hi)]; exact hmp i hi, ⟨hoff.1, apart_below hoff.2 hS hn hrsp⟩,
      fun i hi => hown' _ (hmp i hi) (hno i hi)⟩

end

end ProverAsm.Bus.X64.LayoutOf

end
