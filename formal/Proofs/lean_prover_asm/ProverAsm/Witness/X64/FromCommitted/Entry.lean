module

public import ProverAsm.Contract.KeccakGkr.FromCommitted
public import ProverAsm.Witness.X64.FromCommitted.Head.Facts
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.PoolCarry
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Commit.X64.RegionsRo
import ProverAsm.Heavy

/-!
# `from_committed`: its call

`Fn` is a call of `from_committed`; `Fn.Pre` its contract's precondition. `Fn.Pre.reg` is what the precondition says of a byte
of the arguments' regions (`Fn.rs`: the writable `Fn.rw` and the read-only `Fn.ro`, which may share bytes);
`Fn.Pre.headOk`: the head's cuts start from such a call.
-/

namespace ProverAsm.Witness.X64.FromCommitted

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Semantics LeanVM.Parameters
open ProverAsm.Contract.KeccakGkr
open ProverAsm.Model.KeccakGkr.Witness (Shape)

@[expose] public section

/-- **A call of `from_committed`**; `S'` is the stack of its callees. -/
structure Fn where
  rt : Runtime
  S : Nat
  S' : Nat
  σ : RtState
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  sc : Scratches
  sh : Shape
  inst : Nat
  col : Array K
  m : MachineData

section
variable [Kraken.Labels]

/-- The contract's precondition. -/
def Fn.Pre (c : Fn) : Prop :=
  FromCommittedPre c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.sh c.inst c.col c.m

/-- `IN_TASK`'s address. -/
def Fn.it (c : Fn) : BitVec 64 := c.sc.tbs 0 + addrOf inTaskDtpoffLabel

/-- The regions of the precondition. -/
def Fn.rs (c : Fn) : List (BitVec 64 × Nat) :=
  fromCommittedRegions c.m c.col ++ tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++
    [(c.it, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]

/-- The writable regions of the precondition: the arguments' and `IN_TASK`'s byte. -/
def Fn.rw (c : Fn) : List (BitVec 64 × Nat) := fromCommittedRegions c.m c.col ++ [(c.it, 1)]

/-- The read-only regions of the precondition: the tables, the vtable, the `tls_index`; two may share bytes. -/
def Fn.ro : List (BitVec 64 × Nat) :=
  tableRegions fromCommittedTables ++ vtableRegions (dispatchVtables fromCommittedVtables) ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel]

/-- The head's context. -/
def Fn.head (c : Fn) : Head.Ctx where
  x := { m0 := c.m, rt := c.rt, S := c.S, S' := c.S', σ0 := c.σ, nLog := c.sh.nLog, depth := c.sh.depth, written := 0,
         ext := 0, it := c.it, sv := 0 }
  inst := c.inst
  col := reg c.m .r8
  len := c.col.size
  tb := c.sc.tbs 0
  T := c.T

end

end

public section

variable [Kraken.Labels] {c : Fn}

/-- The precondition's `RegionsRo`. -/
theorem Fn.Pre.regionsRo (h : c.Pre) : RegionsRo c.σ c.m c.S c.rw Fn.ro := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -⟩ := h
  exact hR

/-- A region of the precondition is writable or read-only. -/
theorem Fn.rs_mem {r : BitVec 64 × Nat} (hr : r ∈ c.rs) : r ∈ c.rw ++ Fn.ro := by
  simp only [Fn.rs, Fn.rw, Fn.ro, List.mem_append] at hr ⊢
  tauto

theorem Fn.rw_res : (reg c.m .rdi, 88) ∈ c.rw := by simp [Fn.rw, fromCommittedRegions]
theorem Fn.rw_it : (c.it, 1) ∈ c.rw := by simp [Fn.rw]
theorem Fn.ro_tab {t : Label × List UInt8} (h : t ∈ fromCommittedTables) : (addrOf t.1, t.2.length) ∈ Fn.ro :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, h, rfl⟩))

theorem Fn.Pre.res_mem : (reg c.m .rdi, 88) ∈ c.rs := by simp [Fn.rs, fromCommittedRegions]
theorem Fn.Pre.col_mem : (reg c.m .r8, 8 * c.col.size) ∈ c.rs := by simp [Fn.rs, fromCommittedRegions]
theorem Fn.Pre.it_mem : (c.it, 1) ∈ c.rs := by simp [Fn.rs]
theorem Fn.Pre.tls_mem : (addrOf inTaskTlsIndexLabel, 16) ∈ c.rs := by simp [Fn.rs, tlsIndexRegions]
theorem Fn.Pre.tab_mem {t : Label × List UInt8} (h : t ∈ fromCommittedTables) : (addrOf t.1, t.2.length) ∈ c.rs := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
  exact List.mem_map.mpr ⟨t, h, rfl⟩

/-- **A byte of an argument's region**: off the stack, none of the runtime's, in no GOT slot, in no worker's scratch, none of
what the pool reads or its threads write. -/
theorem Fn.Pre.reg (h : c.Pre) {r : BitVec 64 × Nat} (hr : r ∈ c.rs) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ scratchRet c.m c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧
      ¬ (DispatchReads c.pool c.wp c.T c.cell c.m.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m.dmem q) := by
  obtain ⟨⟨hnw, hap⟩, ho, hg⟩ := h.regionsRo.entry (Fn.rs_mem hr)
  obtain ⟨-, -, hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hS, -, -, hSA, -⟩ := h
  have hin : InRegions c.rs q := ⟨r, hr, hq⟩
  obtain ⟨i, hi, rfl⟩ := Tramp.eq_add_of_inRange hq
  refine ⟨fun hs ↦ ?_, ho i hi, fun l hl j hj hx ↦ hg l hl j hj ?_, fun hx ↦ hS _ hx hin, fun hx ↦ ?_⟩
  · have hst := hrt.1
    unfold StackOk at hst
    have hS1 : (rspOf c.m - BitVec.ofNat 64 c.S).toNat = (rspOf c.m).toNat - c.S := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    unfold scratchRet at hs
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [Sym.inRange_iff (by rw [hS1]; omega), hS1] at hs
    rw [Sym.inRange_iff (by omega)] at hq
    rw [hS1] at hap
    omega
  · rw [Tramp.inRange_one.mp hx]; exact Tramp.Run.inRange_add hi
  · obtain ⟨-, -, -, h4⟩ := hSA.2.2.2.1 _ hx
    obtain ⟨r', hr', hx'⟩ := hin
    exact h4 ⟨r', List.mem_append_right _ hr', hx'⟩

theorem Fn.Pre.noWrap (h : c.Pre) {r : BitVec 64 × Nat} (hr : r ∈ c.rs) : NoWrap r.1 r.2 :=
  (h.regionsRo.entry (Fn.rs_mem hr)).1.1

/-- An argument's region that is mapped is an `Area` of the head's. -/
theorem Fn.Pre.area (h : c.Pre) {r : BitVec 64 × Nat} (hr : r ∈ c.rs) (hm : Mapped c.m.dmem r.1 r.2) :
    Tail.Area c.head.x r.1 r.2 := by
  refine ⟨hm, h.noWrap hr, fun l hl i hi hx ↦ ?_, fun i hi ↦ ?_⟩
  · exact (h.reg hr hx).2.2.1 l hl i hi (Tramp.inRange_one.mpr rfl)
  · obtain ⟨h1, h2, -⟩ := h.reg hr (Tramp.Run.inRange_add hi)
    exact ⟨h1, fun ho ↦ ho.elim h2 fun hx ↦ absurd hx (Nat.not_lt_zero _)⟩

/-- A byte that a dispatch reads: mapped, off the stack, none of the runtime's, in no GOT slot, in no worker's scratch. -/
theorem Fn.Pre.reads (h : c.Pre) {q : BitVec 64}
    (hq : DispatchReads c.pool c.wp c.T c.cell c.m.dmem q ∨ WorkerMem c.σ c.wp c.T c.sc.tbs c.m.dmem q) :
    ¬ scratchRet c.m c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧ ¬ InRegions c.rs q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSA, -⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hSA.2.2.2.1 _ hq
  exact ⟨h1, h2, h3, fun ⟨r, hr, hx⟩ ↦ h4 ⟨r, List.mem_append_left _ hr, hx⟩,
    fun ⟨r, hr, hx⟩ ↦ h4 ⟨r, List.mem_append_right _ hr, hx⟩⟩

theorem Fn.Pre.poolReady (h : c.Pre) : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m.dmem := h.2.2.2.1

/-- **The number of threads is a word**: the workers' array's length, or `1`. -/
theorem Fn.Pre.T_lt (h : c.Pre) : c.T < 2 ^ 64 := by
  by_cases hT : 2 ≤ c.T
  · have hw := ((h.poolReady.1.2.1 hT).words).2.2.2.2.1
    exact hw.2 ▸ wordOf_lt_pow _ _ 8
  · omega

/-- **The shape's bound**, from the column's length. -/
theorem Fn.Pre.nLog_lt (h : c.Pre) : c.sh.nLog < 60 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h9, -, h25, -⟩ := h
  have h1 := (NativeRustcX64.reg c.m .r9).isLt
  rw [h9] at h1
  refine Classical.byContradiction fun hn ↦ ?_
  have h2 : 2 ^ 60 ≤ 2 ^ c.sh.nLog := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 25 * 2 ^ c.sh.nLog ≤ c.col.size := h25
  omega

omit [Kraken.Labels] in
/-- A word of a table. -/
theorem wordAt_table {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) {o v : Nat} (hv : v < 256 ^ 8)
    (hb : ∀ i < 8, bs[o + i]? = some (UInt8.ofNat (v / 256 ^ i))) : WordAt d (a + BitVec.ofNat 64 o) 8 v := by
  refine wordAt_of_digits hv fun i hi ↦ ?_
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp (hb i hi)
  have := h (o + i) hlt
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, he] at this
  exact this

omit [Kraken.Labels] in
theorem pool_mem (i : Nat) (h : i < fromCommittedPools.length) :
    ((fromCommittedPools[i]).1, (fromCommittedPools[i]).2) ∈ fromCommittedTables :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem h))))

omit [Kraken.Labels] in
theorem pools_bytes : ∀ q ∈ Head.poolVals, ∃ bs, (q.1, bs) ∈ fromCommittedTables ∧ q.2.2 < 256 ^ 8 ∧
    ∀ i < 8, bs[q.2.1 + i]? = some (UInt8.ofNat (q.2.2 / 256 ^ i)) := by
  intro q hq
  simp only [Head.poolVals, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 4 exact ⟨_, pool_mem 0 (by decide), by decide, by decide +kernel⟩
  · exact ⟨_, pool_mem 1 (by decide), by decide, by decide +kernel⟩
  · exact ⟨_, pool_mem 2 (by decide), by decide, by decide +kernel⟩
  · exact ⟨_, pool_mem 3 (by decide), by decide, by decide +kernel⟩
  · exact ⟨_, pool_mem 4 (by decide), by decide, by decide +kernel⟩
  · exact ⟨_, pool_mem 5 (by decide), by decide, by decide +kernel⟩

omit [Kraken.Labels] in
theorem labR_tables : ∀ q ∈ Head.labR.tail, q = (topologyLabel, 20) ∨ q = (poolLabel, 12) ∨
    ∃ bs, (q.1, bs) ∈ fromCommittedTables ∧ bs.length = q.2 := by
  intro q hq
  simp only [Head.labR, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inr ⟨_, pool_mem 0 (by decide), by decide +kernel⟩)
  · exact .inr (.inr ⟨_, pool_mem 1 (by decide), by decide +kernel⟩)
  · exact .inr (.inr ⟨_, pool_mem 2 (by decide), by decide +kernel⟩)
  · exact .inr (.inr ⟨_, pool_mem 3 (by decide), by decide +kernel⟩)
  · exact .inr (.inr ⟨_, pool_mem 4 (by decide), by decide +kernel⟩)
  · exact .inr (.inr ⟨_, pool_mem 5 (by decide), by decide +kernel⟩)
  · exact .inl rfl
  · exact .inr (.inl rfl)

omit [Kraken.Labels] in
/-- **The tables of `block_lanes_into`** are among the function's. -/
theorem tabs_sub {t : Label × List UInt8} (h : t ∈ BlockLanes.Into.tabs) : t ∈ fromCommittedTables := by
  simp only [BlockLanes.Into.tabs, fromCommittedTables, List.mem_append] at *
  rcases h with (h | h) | h
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)
  · exact .inr h

/-- Two of the arguments' regions are apart: `IN_TASK`, and another. -/
theorem Fn.Pre.itApart (h : c.Pre) {r : BitVec 64 × Nat} (hr : r ∈ c.rs) (hne : 1 < r.2) : Apart c.it 1 r.1 r.2 := by
  rcases List.mem_append.mp (Fn.rs_mem hr) with hr | hr
  · refine pairwise_of_mem (fun a b h ↦ ?_) h.regionsRo.pw Fn.rw_it hr fun e ↦ ?_
    · unfold Apart at *; omega
    · rw [← e] at hne; exact absurd hne (Nat.lt_irrefl 1)
  · exact h.regionsRo.cross' Fn.rw_it hr

/-- **The head's cuts start from a call.** -/
theorem Fn.Pre.headOk (h : c.Pre) (hS : c.S' + 224 ≤ c.S) : Head.Ok c.head := by
  have hr := fun {r} ↦ h.reg (r := r)
  have hnl := h.nLog_lt
  have hTlt := h.T_lt
  have h' := h
  obtain ⟨hdf, hal, hrt, hP, h4, h5, hv, h7, h8, h9, hcol, h25, hsz, hmr, htab, hali, hvt, hrc, htm, hto, hitz, -, hScr, -, hrod, hSA, -⟩ := h'
  have num : ∀ {r : Reg64} {n : Nat}, (NativeRustcX64.reg c.m r).toNat = n → c.m.regs.get64 r = BitVec.ofNat 64 n := fun {r n} e ↦ by
    rw [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have tab : ∀ {t}, t ∈ fromCommittedTables → Tail.Area c.head.x (addrOf t.1) t.2.length := fun ht ↦
    h.area (Fn.Pre.tab_mem ht) fun i hi ↦ Option.isSome_iff_exists.mpr ⟨_, (htab _ ht).1.1 i hi⟩
  have itA : Tail.Area c.head.x c.it 1 := h.area Fn.Pre.it_mem hitz.1
  have hst : ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q →
      ¬ scratchRet c.m c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧ ¬ InRegions c.rs q := fun q hq ↦
    h.reads (.inl (hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))))
  have stat : ∀ {a : BitVec 64} {n : Nat}, Mapped c.m.dmem a n → NoWrap a n → (∀ q, InRange a n q →
      ¬ scratchRet c.m c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧ ¬ InRegions c.rs q) →
      Tail.Area c.head.x a n := fun hm hn hq ↦
    ⟨hm, hn, fun l hl i hi hx ↦ (hq _ hx).2.2.1 l hl i hi (Tramp.inRange_one.mpr rfl), fun i hi ↦ by
      obtain ⟨h1, h2, -⟩ := hq _ (Tramp.Run.inRange_add hi)
      exact ⟨h1, fun ho ↦ ho.elim h2 fun hx ↦ absurd hx (Nat.not_lt_zero _)⟩⟩
  have topoM : Mapped c.m.dmem (addrOf topologyLabel) 20 := by
    obtain ⟨_, _, w1, w2, w3, -⟩ := hP.1.1
    intro i hi
    by_cases h1 : i < 8
    · exact w1.1 i h1
    · by_cases h2 : i < 16
      · have := w2.1 (i - 8) (by omega)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
      · have := w3.1 (i - 16) (by omega)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega] at this
  have ro : ∀ q ∈ Head.labR.tail, Tail.Area c.head.x (addrOf q.1) q.2 := fun q hq ↦ by
    rcases labR_tables q hq with rfl | rfl | ⟨bs, hb, hl⟩
    · exact stat topoM hSA.2.1 fun q hq ↦ hst q (.inl hq)
    · exact stat hP.1.2.2.2.2.2.2.2.1 hSA.2.2.1 fun q hq ↦ hst q (.inr hq)
    · rw [← hl]; exact tab hb
  have hdiv : 2 ^ c.sh.nLog < 2 ^ 60 := Nat.pow_lt_pow_right (by decide) hnl
  refine
    { x :=
        { stack := hrt.1, align := hal, big := hS, rtAt := ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩,
          offStack := fun p hp ho ↦ ho.elim (hrt.2.2.2.1 p hp) fun hx ↦ absurd hx (Nat.not_lt_zero _),
          gotOff := hrt.2.2.2.2.2, svLive := fun h ↦ absurd h (Nat.lt_irrefl 0), resArea := h.area Fn.Pre.res_mem hmr,
          itArea := itA, resIt := (h.itApart Fn.Pre.res_mem (show 1 < 88 by decide)).symm, tables := fun t ht ↦ htab t (tabs_sub ht),
          tabOff := fun t ht i hi ↦ ?_, nLog9 := hv.nLog_ge, nLog60 := hnl, depthPos := hv.depth_pos, depthDvd := hv.depth_dvd,
          writtenLe := Nat.zero_le _, extLt := by show 320000 * 0 < _; decide },
      w0 := rfl, itEq := rfl, rsi := num h4, rdx := num h5, rcx := num h7, r8 := rfl, r9 := num h9, df := hdf, instLe := h8,
      lenGe := h25, lenLt := by rw [← show _ = c.head.len from h9]; exact (NativeRustcX64.reg c.m .r9).isLt, sizeLt := hsz, ro := ro,
      itRo := fun q hq ↦ ?_, pools := fun q hq ↦ ?_, poolAl := hali (".LCPI205_0", 32) (by decide), topo := hP.1.1, TLt := hTlt,
      itZero := hitz, tlsArea := h.area Fn.Pre.tls_mem htm, tlsOff := hto }
  · have hm := Fn.Pre.tab_mem (c := c) (tabs_sub ht)
    have hx : InRange (addrOf t.1) t.2.length ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := Tramp.Run.inRange_add hi
    have ap := fun {r : BitVec 64 × Nat} (hr : r ∈ c.rw) (hx' : InRange r.1 r.2 _) ↦
      h.regionsRo.not_shared hr (Fn.ro_tab (tabs_sub ht)) hx' hx
    exact ⟨fun ho ↦ ho.elim (h.reg hm hx).2.1 fun hx ↦ absurd hx (Nat.not_lt_zero _), ap Fn.rw_res, ap Fn.rw_it⟩
  · rcases labR_tables q hq with rfl | rfl | ⟨bs, hb, hl⟩
    · refine Tramp.Run.apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ ?_
      exact (hst _ (.inl (Tramp.Run.inRange_add hj))).2.2.2.2 (e ▸ ⟨_, Fn.Pre.it_mem, Tramp.Run.inRange_add hi⟩)
    · refine Tramp.Run.apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ ?_
      exact (hst _ (.inr (Tramp.Run.inRange_add hj))).2.2.2.2 (e ▸ ⟨_, Fn.Pre.it_mem, Tramp.Run.inRange_add hi⟩)
    · have := h.itApart (Fn.Pre.tab_mem hb) (by
        show 1 < bs.length
        rw [hl]
        have : ∀ q ∈ Head.labR.tail, 1 < q.2 := by decide
        exact this q hq)
      rw [← hl]; exact this
  · obtain ⟨bs, hb, hv, hby⟩ := pools_bytes q hq
    exact wordAt_table (htab _ hb).1.1 hv hby

#guard_axioms Fn.Pre.headOk

end

end ProverAsm.Witness.X64.FromCommitted
