module

public import ProverAsm.Contract.Prove.FormStep
public import ProverAsm.Contract.Prove.RoImage
public import ProverAsm.Layout.FillJob.Inv
public import ProverAsm.Runtime.DispatchRt

/-!
# `Leaves` across a run that gives blocks back

A function of the one form (`Form.lean`) may free blocks it was given, or that a callee handed out, with no dispatch.
The runtime's state then changes, and the pool's must hold at the new one.

* `EnvVocab.Swaps`: the pool's state with the runtime in another state with the same threads, which owns none of the
  bytes that a dispatch reads, has no new block that holds one, and keeps the blocks that hold them and the
  scratches' lines; every byte of a dispatch is data memory.
  `poolSwaps`: both hold of this line's words (`poolVocab`).
* `Leaves.widen`: a call that is given more blocks leaves no less.
* `Leaves.free`: `Leaves` across a run that writes the function's own bytes and gives the blocks `F` back.
-/

namespace ProverAsm.Contract.Prove.Form

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement
open ProverAsm.Statement.Commit.X64 (InRegions PoolReady)
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem TableStep tableNew tableLabel tableBytes)

public section

/-- **The pool's state and the runtime's.**
- `bytes_mapped`: every byte that a dispatch reads or writes is data memory;
- `state_step`: the pool's state holds with the runtime at `σ'`, which has the same threads, owns no byte a dispatch
  reads, has no new live block that holds such a byte, and keeps the live blocks that hold one and the scratches'
  lines. So a call that allocates or frees without a dispatch keeps the state. -/
structure EnvVocab.Swaps [Kraken.Labels] (V : EnvVocab) : Prop where
  bytes_mapped : ∀ {E : V.Env} {σ : RtState} {d : DataMem} {p : BitVec 64}, V.State E σ d → V.Bytes E d p →
    (d.get? p).isSome
  state_step : ∀ {E : V.Env} {σ σ' : RtState} {d : DataMem}, V.State E σ d →
    SameThreads σ σ' → LiveApart σ' d → (∀ q, V.Reads E d q → ¬ σ'.own q) →
    (∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, V.Reads E d q → ¬ InRange b.1 b.2 q) →
    (∀ b ∈ σ.live, ((∃ q, V.Reads E d q ∧ InRange b.1 b.2 q) ∨ b ∈ V.lines E) → b ∈ σ'.live) → V.State E σ' d

/-! ## This line's words -/

section
variable [Kraken.Labels] {σ σ' : RtState} {d : DataMem}

omit [Kraken.Labels] in
/-- A byte of a mapped range is data memory. -/
private theorem mapped_in {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) :
    (d.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := InRange.offset hq
  exact h i hi

/-- `g_pow`'s `TABLES` with the runtime in another state: its bytes not the runtime's, its buffers live. -/
private theorem tables_swap (h : GPowTablesAt σ d) (hown : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → ¬ σ'.own q)
    (hl : ∀ b ∈ gPowBlocks d, 0 < b.2 → b ∈ σ.live → b ∈ σ'.live) : GPowTablesAt σ' d := by
  obtain ⟨-, hm, hn, ha, hst⟩ := h
  refine ⟨fun i hi ↦ hown _ (ProverAsm.Runtime.inRange_add hi), hm, hn, ha, hst.imp_right fun ⟨h0, hk⟩ ↦
    ⟨h0, fun k hk2 ↦ ?_⟩⟩
  obtain ⟨buf, cap, hc, hb, h1, h2, h4, h3⟩ := hk k hk2
  exact ⟨buf, cap, hc, hb, h1, h2, hl _ (ProverAsm.Contract.Layout.vec_mem_gPowBlocks h0 hk2 hc hb)
    (by show 0 < 8 * cap; omega) h4, h3⟩

variable {E : PoolEnv}

omit [Kraken.Labels] in
/-- A range that is not empty holds its base. -/
private theorem range_base {a : BitVec 64} {n : Nat} (h : 0 < n) : InRange a n a := by
  unfold InRange
  rw [BitVec.sub_self]
  exact h

/-- Every word of a worker's thread is among the bytes a dispatch reads. -/
private theorem word_reads (hid : E.cell = E.sc.tbs 0 + addrOf workerIdDtpoffLabel) {i : Nat} (hi : i < E.T)
    {q : BitVec 64} (hq : ThreadWord E.sc.tbs i q) : E.Reads d q := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · rcases hq with hq | ⟨h0, -⟩
    · exact .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inl (by rw [hid]; exact hq))))))))
    · exact absurd h0 (Nat.lt_irrefl 0)
  · exact .inr (.inr (.inr (.inl ⟨by omega, .inl ⟨i, h0, hi, .inr hq⟩⟩)))

omit [Kraken.Labels] in
/-- Two ranges with no byte in common, neither empty, are apart. -/
private theorem apart_bytes {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (h : ∀ q, InRange a n q → ¬ InRange b k q) : Apart a n b k := by
  have ha := h a (range_base hn)
  have hb : ¬ InRange a n b := fun h1 ↦ h b h1 (range_base hk)
  unfold InRange at ha hb
  unfold Apart
  rw [BitVec.toNat_sub] at ha hb
  have h1 := a.isLt
  have h2 := b.isLt
  omega

/-- The read-only data stay apart from the live blocks. -/
private theorem ro_step (hap : ∀ r ∈ proveRo, ∀ b ∈ σ.live, Apart r.1 r.2 b.1 b.2) (hla : LiveApart σ' d)
    (hro : ∀ r ∈ proveRo, ∀ q, InRange r.1 r.2 q → E.Reads d q)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, E.Reads d q → ¬ InRange b.1 b.2 q) :
    ∀ r ∈ proveRo, ∀ b ∈ σ'.live, Apart r.1 r.2 b.1 b.2 := fun r hr b hb ↦ by
  by_cases h : b ∈ σ.live
  · exact hap r hr b h
  · exact apart_bytes (proveRo_host r hr).1 (hla.2.2 b hb).2.2.2.2.1 fun q hq ↦ hnew b hb h q (hro r hr q hq)

/-- What a start needs of the threads' memory depends on the threads only. -/
private theorem startReady_threads (ht : SameThreads σ σ') {T : Nat} {tbs : Nat → BitVec 64}
    (h : StartReady σ T tbs d) : StartReady σ' T tbs d := by
  unfold StartReady StartApart StartMem at h ⊢
  rwa [ht.2]

/-- The pool that is set up, with the runtime in another state. -/
private theorem up_step {m : MachineData} (h : E.Up σ m) (hthr : SameThreads σ σ') (hla : LiveApart σ' m.dmem)
    (hno : ∀ q, E.Reads m.dmem q → ¬ σ'.own q)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, E.Reads m.dmem q → ¬ InRange b.1 b.2 q)
    (hkeep : ∀ b ∈ σ.live, ((∃ q, E.Reads m.dmem q ∧ InRange b.1 b.2 q) ∨ b ∈ E.sc.blocks E.T) → b ∈ σ'.live) :
    E.Up σ' m := by
  obtain ⟨hup, hT, ⟨htb, hpr, hin, hg, hrs, hap, hhu, hmap⟩, hrec, hsr, hto⟩ := h
  refine ⟨hup, hT, ⟨htb, PoolReady.of_agree_lines hpr hthr hla
      (fun i hi q hq ↦ ((hpr.1.2.2.2.1 i hi).2.2.2.2.2.1 q hq).1) (fun _ _ _ ↦ rfl)
      (fun i hi _ hb ↦ hkeep _ hb (.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
      (fun b hb hP ↦ ?_) (fun q hq ho ↦ absurd ho (hno q ?_)) (fun b hb ↦ ?_), hin,
    tables_swap hg (fun q hq ↦ hno q (.inl (.inl (.inr (.inr (.inl hq)))))) (fun b hb h0 hl ↦
      hkeep b hl (.inl ⟨b.1, .inl (.inl (.inr (.inr (.inr (.inl ⟨b, hb, range_base h0⟩))))), range_base h0⟩)),
    fun r hr ↦ ⟨(hrs r hr).1, fun i hi ↦
      ⟨hno _ (.inl (.inl (.inr (.inr (.inr (.inr ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩)))))),
        ((hrs r hr).2 i hi).2⟩⟩,
    ro_step hap hla (fun r hr q hq ↦ .inl (.inl (.inr (.inr (.inr (.inr ⟨r, hr, hq⟩)))))) hnew, hhu, hmap⟩,
    fun i h0 hi ↦ (hrec i h0 hi).trans (congrFun hthr.2 i).symm, startReady_threads hthr hsr, hto⟩
  · rcases hP with ⟨q, hin', hq⟩ | ⟨i, h0, hi, rfl⟩
    · exact hkeep b hb (.inl ⟨q, .inl (.inl (.inl (.inl (.inl hq)))), hin'⟩)
    · exact hkeep _ hb (.inl ⟨σ.thr i, .inr (.inr (.inr (.inl ⟨by omega, .inl ⟨i, h0, hi, .inl (by
        rw [hrec i h0 hi]; exact range_base (by decide))⟩⟩))), range_base (show 0 < threadBytes by decide)⟩)
  · rcases hq with hq | ⟨i, hi, hq | hq⟩
    · exact .inl (.inl (.inl (.inl (.inl hq))))
    · exact .inl (.inl (.inl (.inr ⟨i, hi, hq⟩)))
    · exact word_reads hpr.1.2.2.2.2.1 hi hq
  · refine or_iff_not_imp_left.mpr fun hn i hi q hq ↦ hnew b hb hn q (hq.elim (fun hq ↦ ?_) fun hq ↦ ?_)
    · exact .inl (.inl (.inl (.inr ⟨i, hi, hq⟩)))
    · exact word_reads hpr.1.2.2.2.2.1 hi hq

/-- The pool that is not set up, with the runtime in another state. -/
private theorem down_step {m : MachineData} (h : E.Down σ m) (hthr : SameThreads σ σ') (hla : LiveApart σ' m.dmem)
    (hno : ∀ q, E.Reads m.dmem q → ¬ σ'.own q)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ q, E.Reads m.dmem q → ¬ InRange b.1 b.2 q)
    (hkeep : ∀ b ∈ σ.live, ((∃ q, E.Reads m.dmem q ∧ InRange b.1 b.2 q) ∨ b ∈ E.sc.blocks E.T) → b ∈ σ'.live) :
    E.Down σ' m := by
  obtain ⟨hup, hT, ⟨htb, htopo, ⟨h1, h2, h3, h4, h5, h6, h7, h8, htl, hcg⟩, hnw, hga, hin, hg, hro, hap, hhu, hmap⟩,
    hstd, hr, ha1, ha2, ⟨him, hsec, hid, hw0⟩, hz, hlast⟩ := h
  have hu : ∀ q, ProveUninitReads E.cell E.tb E.sc m.dmem q → ¬ σ'.own q := fun q hq ↦ hno q (.inl (.inr hq))
  refine ⟨hup, hT, ⟨htb, htopo, ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun i hi ↦ ?_, hcg⟩, hnw, hga, hin,
    tables_swap hg (fun q hq ↦ hu q (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))) (fun b hb h0 hl ↦
      hkeep b hl (.inl ⟨b.1, .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨b, hb, range_base h0⟩))))))))), range_base h0⟩)),
    fun r hr ↦ ⟨(hro r hr).1, fun i hi ↦ hu _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩))))))))⟩,
    ro_step hap hla (fun r hr q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨r, hr, hq⟩)))))))))) hnew, hhu, hmap⟩,
    hstd, fun r hr' ↦ ⟨(hr r hr').1, (hr r hr').2.1, (hr r hr').2.2.1, fun p hp ↦
      ⟨hno p (.inr (.inr (.inl ⟨hup, .inl ⟨r, hr', hp⟩⟩))), ((hr r hr').2.2.2 p hp).2⟩⟩, ha1, ha2,
    ⟨fun r hr' ↦ ⟨(him r hr').1, (him r hr').2.1, (him r hr').2.2.1, fun i hi ↦ ?_⟩, hsec, hid, hw0⟩,
    fun i hi ↦ (congrFun hthr.1 i).trans (hz i hi), hlast⟩
  · obtain rfl : i = 0 := by omega
    obtain ⟨hsa, hlv, hdj, hno', htls, hw, hlb⟩ := htl 0 hi
    have hcr : ∀ p, InRange (scratchCell (E.sc.tbs 0) E.sc.off) scratchCellBytes p →
        ProveUninitReads E.cell E.tb E.sc m.dmem p := fun p hp ↦
      .inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_flatMap.mpr
        ⟨0, List.mem_range.mpr hi, List.mem_cons_self⟩, hp⟩)))))
    exact ⟨hsa, fun h0 ↦ hkeep _ (hlv h0) (.inr (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)), hdj,
      fun p hp ↦ ⟨hu p (hcr p hp), (hno' p hp).2⟩,
      (congrFun hthr.1 0).trans htls,
      fun p hp ↦ ⟨(hw p hp).1, hno p (word_reads h6 (by omega) hp), (hw p hp).2.2⟩,
      fun p hp b hb ↦ by
        by_cases hl : b ∈ σ.live
        · exact hlb p hp b hl
        · exact hnew b hb hl p (hp.elim (fun hp ↦ .inl (.inr (hcr p hp))) (word_reads h6 (by omega)))⟩
  · rcases List.mem_append.mp hr' with h | h
    · exact hno _ (.inr (.inr (.inl ⟨hup, .inr ⟨r, h, ProverAsm.Runtime.inRange_add hi⟩⟩)))
    · exact hu _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨r, List.mem_append_right _ h, ProverAsm.Runtime.inRange_add hi⟩))))))))

/-- A byte of the scratches is data memory, where the lines are. -/
private theorem scratch_mapped {T : Nat} {sc : ProverAsm.Statement.Commit.X64.Scratches} {q : BitVec 64}
    (ht : TlsScratch σ T sc.tbs sc.off sc.lines d) (hq : InRegions (sc.regions T) q) : (d.get? q).isSome := by
  obtain ⟨r, hr, hq⟩ := hq
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hs := (ht i (List.mem_range.mp hi)).1
  rcases List.mem_cons.mp hr with rfl | hr
  · exact mapped_in hs.2.2.2.2.2.2.2.2.1 hq
  · obtain rfl := List.mem_singleton.mp hr
    exact mapped_in hs.2.2.2.2.2.2.2.1 hq

/-- The bytes that a dispatch reads are data memory. -/
private theorem reads_mapped {m : MachineData} (hst : E.State σ m) {p : BitVec 64} (hp : E.Reads m.dmem p) :
    (m.dmem.get? p).isSome := by
  obtain ⟨hst, hstd⟩ := hst
  rcases hp with hp | ⟨r, hr, hp⟩ | ⟨hu, hp⟩ | ⟨h2, hp⟩ | ⟨h2, hp⟩
  · rcases hst with ⟨-, -, h, -⟩ | ⟨-, hT, h, -⟩
    · exact h.2.2.2.2.2.2.2 p hp
    · refine h.2.2.2.2.2.2.2.2.2.2 p (hp.elim (fun hp ↦ ?_) id)
      rw [hT] at hp
      exact uninitReads_of_one hp
  · exact mapped_in (hstd.2.2 r hr).1 hp
  · rcases hst with ⟨hu', -⟩ | ⟨-, -, -, h⟩
    · rw [hu] at hu'
      cases hu'
    · rcases hp with ⟨r, hr, hp⟩ | ⟨r, hr, hp⟩
      · exact mapped_in (h.2.1 r hr).1 hp
      · exact mapped_in (h.2.2.2.2.1.1 r (List.mem_append_left _ hr)).1 hp
  · rcases hst with ⟨-, -, h, hrec, hsr, -⟩ | ⟨-, hT, -⟩
    · rcases hp with ⟨i, h0, hi, hp | hp⟩ | hp
      · exact (hsr h2).1 p (.inl (.inl ⟨i, h0, hi, .inl (by rw [← hrec i h0 hi]; exact hp)⟩))
      · exact ((h.2.1.1.2.2.2.1 i hi).2.2.2.2.2.1 p hp).1
      · exact (hsr h2).1 p (.inl (.inr hp))
    · omega
  · rcases hst with ⟨-, -, -, -, hsr, -⟩ | ⟨-, hT, -⟩
    · exact (hsr h2).1 p (.inr hp)
    · omega

/-- And so are those that it writes. -/
private theorem writes_mapped {m : MachineData} (hst : E.State σ m) {p : BitVec 64} (hp : E.Writes m.dmem p) :
    (m.dmem.get? p).isSome := by
  have hrd := fun h ↦ reads_mapped hst (p := p) h
  rcases hp with hp | hp | hp | hp | hp | ⟨hu, hp⟩ | hp
  · exact hrd (.inl (.inr (.inl hp)))
  · exact hrd (.inl (.inr (.inr (.inl hp))))
  · exact hrd (.inl (.inl (.inl (.inl (.inl hp)))))
  · rcases hst.1 with ⟨-, -, h, -⟩ | ⟨-, hT, h, -⟩
    · exact scratch_mapped h.2.1.1.2.2.2.1 hp
    · rw [hT] at hp
      exact scratch_mapped h.2.2.1.2.2.2.2.2.2.2.2.1 hp
  · exact hrd (.inl (.inl (.inr (.inl hp))))
  · exact hrd (.inr (.inr (.inl ⟨hu, .inl hp⟩)))
  · exact hrd (.inr (.inr (.inr (.inl hp))))

end

/-- **`Swaps` holds of this line's words.** -/
theorem poolSwaps [Kraken.Labels] (I : PoolEnv → Nat → MachineData → Prop) : (poolVocab I).Swaps where
  bytes_mapped {_ _ d _} hst hp :=
    hp.elim (reads_mapped (hst { regs := {}, dmem := d } rfl)) (writes_mapped (hst { regs := {}, dmem := d } rfl))
  state_step {_ _ _ _} hst hthr hla hno hnew hkeep m hm := by
    subst hm
    obtain ⟨h, h1, h2, h3⟩ := hst m rfl
    exact ⟨h.imp (fun h ↦ up_step h hthr hla hno hnew hkeep) fun h ↦ down_step h hthr hla hno hnew hkeep, h1, h2,
      fun r hr ↦ ⟨(h3 r hr).1, (h3 r hr).2.1, (h3 r hr).2.2.1, fun i hi ↦
        hno _ (.inr (.inl ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩))⟩⟩

/-! ## `TABLE` -/

section
variable [Kraken.Labels] {σ σ' : RtState} {d : DataMem} {dt : Option GPowHdr}

/-- `TABLE`'s bytes are data memory, none the runtime's. -/
private theorem table_byte (h : DlogTableAt σ d dt) (hla : LiveApart σ d) {p : BitVec 64} (hp : TableMem dt p) :
    (d.get? p).isSome ∧ ¬ σ.own p := by
  obtain ⟨hm, -, hno, -, hw⟩ := h
  rcases hp with hp | ⟨g, rfl, b, hb, hp⟩
  · exact ⟨mapped_in hm hp, hno p ⟨_, List.mem_singleton_self _, hp⟩⟩
  · obtain ⟨i, hi, rfl⟩ := InRange.offset hp
    have hbl := hw.2.2.2.1 b hb
    exact ⟨hbl.2.1 i hi, hla.1 b hbl.1 i hi⟩

/-- `TABLE` with the runtime in another state: its bytes not the runtime's, its blocks live. -/
private theorem table_swap (h : DlogTableAt σ d dt) (hno : ∀ p, TableMem dt p → ¬ σ'.own p)
    (hl : ∀ b ∈ σ.live, (∀ i < b.2, TableMem dt (b.1 + BitVec.ofNat 64 i)) → b ∈ σ'.live) : DlogTableAt σ' d dt := by
  obtain ⟨hm, hnw, -, hgot, hw⟩ := h
  refine ⟨hm, hnw, fun p ⟨r, hr, hp⟩ ↦ hno p (.inl (by rw [List.mem_singleton.mp hr] at hp; exact hp)), hgot, ?_⟩
  cases dt with
  | none => exact hw
  | some g =>
    obtain ⟨h0, h1, h2, hbl, h3⟩ := hw
    exact ⟨h0, h1, h2, fun b hb ↦ ⟨hl b (hbl b hb).1 fun i hi ↦
      .inr ⟨g, rfl, b, hb, ProverAsm.Runtime.inRange_add hi⟩, (hbl b hb).2⟩, h3⟩

end

/-! ## `Leaves` -/

variable [Kraken.Labels] {V : EnvVocab} {rt : Runtime} {S : Nat} {σ σ1 σ2 : RtState} {E E1 : V.Env}
  {dt dt1 : Option GPowHdr} {W : BitVec 64 → Prop} {Gv bl : List HeapBlock} {m m1 : MachineData}

omit [Kraken.Labels] in
private theorem source_mono {Gv' : List HeapBlock} (hG : ∀ b ∈ Gv, b ∈ Gv') {p : BitVec 64}
    (h : Source σ m (Freed V E Gv) p) : Source σ m (Freed V E Gv') p :=
  h.imp_right fun h ↦ h.imp_right fun ⟨b, hb, hp⟩ ↦ ⟨b, hb.imp_left (hG b), hp⟩

/-- **A call that is given more blocks leaves no less.** -/
theorem Leaves.widen {Gv' : List HeapBlock} (h : Leaves V rt S σ σ1 E E1 dt dt1 W Gv bl m m1)
    (hG : ∀ b ∈ Gv, b ∈ Gv') : Leaves V rt S σ σ1 E E1 dt dt1 W Gv' bl m m1 := by
  have hin : ∀ p, InRegions Gv p → InRegions Gv' p := fun p ⟨b, hb, hp⟩ ↦ ⟨b, hG b hb, hp⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.post
  exact
    { h with
      post := ⟨⟨h1.1, fun p hp ↦ h1.2 p fun hx ↦ hp (hx.imp_right fun ⟨b, hb, hi⟩ ↦ ⟨b, hb.imp_left (hG b), hi⟩)⟩,
        h2, h3, fun p hp ↦ h4 p fun hx ↦ hp (hx.imp_right fun hx ↦ hx.imp_right fun hx ↦ hx.imp_left
          fun hx ↦ hx.imp_right fun hx ↦ hx.imp_right fun hx ↦ hx.imp_right (hin p)),
        fun p hp ↦ (h5 p hp).imp_right fun hx ↦ hx.imp_right fun hx ↦ hx.imp_right fun hx ↦ hx.imp_right
          fun hx ↦ hx.imp_right (hin p), h6⟩
      own := fun p hp ↦ source_mono hG (h.own p hp)
      live := fun b hb ↦ (h.live b hb).imp_right fun hx i hi ↦ source_mono hG (hx i hi)
      keeps := fun b hb hn ↦ h.keeps b hb fun hx ↦ hn (hx.imp_left (hG b))
      out := ⟨h.out.1, fun b hb ↦ ⟨(h.out.2 b hb).1, (h.out.2 b hb).2.1, fun i hi ↦
        source_mono hG ((h.out.2 b hb).2.2 i hi)⟩⟩
      tableSrc := fun b hb i hi ↦ source_mono hG (h.tableSrc b hb i hi)
      bytes := fun p hp ↦ ⟨(h.bytes p hp).1, (h.bytes p hp).2.1, (h.bytes p hp).2.2.imp_right fun hx ↦
        hx.imp_right fun hx ↦ hx.imp_right (hin p)⟩
      writes := fun p hp ↦ (h.writes p hp).imp_right fun hx ↦ hx.imp_right fun hx ↦ hx.imp_right (hin p)
      lineSrc := fun b hb ↦ (h.lineSrc b hb).imp_right fun hx i hi ↦ source_mono hG (hx i hi) }

/-- **`Leaves` across a run that gives the blocks `F` back**, from `m1` (the runtime at `σ1`) to `m'` (at `σ2`), with no
dispatch and with the same threads: it writes the function's own bytes `R` (clean, of its stack or of `W`), the
runtime's memory, `F` and what was unmapped; the runtime takes only unmapped memory and `F`; the live blocks
but `F` stay live and there is no new one.
`F`'s bytes are ones the call may take, none a dispatch's or `TABLE`'s, and a block of `F` that was live at the entry is
one the call may free. The blocks handed out are now `bl'`: live, from what the call may hand out, off the dispatches'
bytes and `TABLE`'s. -/
theorem Leaves.free (hV : V.Laws) (hW : V.Swaps) (h : Leaves V rt S σ σ1 E E1 dt dt1 W Gv bl m m1)
    {m' : MachineData} {R : BitVec 64 → Prop} {F bl' : List HeapBlock}
    (hso : SameOutside m1.dmem m'.dmem fun p ↦ R p ∨ σ1.own p ∨ InRegions F p ∨ (m1.dmem.get? p).isNone)
    (hk : Kept m1.dmem m'.dmem)
    (hs : SavedOff (fun p ↦ σ.own p ∨ ∃ b, Freed V E Gv b ∧ InRange b.1 b.2 p) m m')
    (hdf : m'.df = false) (hhole : HoleKept m1 m')
    (hrt : rt.Inv σ2 m'.dmem ∧ LiveApart σ2 m'.dmem ∧ GotSlots σ2 m'.dmem) (hthr : SameThreads σ1 σ2)
    (hR : ∀ p, R p → Clean V E σ dt Gv m p ∧ (W p ∨ scratch m S p))
    (hF : ∀ p, InRegions F p → Source σ m (Freed V E Gv) p ∧ ¬ V.Bytes E1 m1.dmem p ∧ ¬ TableMem dt1 p)
    (hFg : ∀ b ∈ F, b ∈ σ.live → Freed V E Gv b)
    (hown : ∀ p, σ2.own p → σ1.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions F p)
    (hsub : ∀ b ∈ σ2.live, b ∈ σ1.live) (hkeep : ∀ b ∈ σ1.live, b ∉ F → b ∈ σ2.live)
    (hout : bl'.Nodup ∧ ∀ b ∈ bl', 0 < b.2 ∧ b ∈ σ2.live ∧
      ∀ i < b.2, Source σ m (Freed V E Gv) (b.1 + BitVec.ofNat 64 i))
    (houtO : ∀ p, InRegions bl' p → ¬ V.Bytes E1 m1.dmem p ∧ ¬ TableMem dt1 p) :
    Leaves V rt S σ σ2 E E1 dt dt1 W Gv bl' m m' := by
  obtain ⟨-, -, hla1, hsame, -, -⟩ := h.post
  have hc := fun p hp ↦ h.clean hV (hR p hp).1
  -- What is not data memory at `m1` was not at `m`, or was released.
  have unm : ∀ p, (m1.dmem.get? p).isNone → Source σ m (Freed V E Gv) p := fun p hp ↦ by
    by_contra hS
    have hm : (m.dmem.get? p).isSome :=
      Option.isSome_iff_ne_none.mpr fun hn ↦ hS (.inr (.inl (by rw [hn]; rfl)))
    have hm1 := h.post.mapped hm (fun ho ↦ hS (.inl ho)) fun hb ↦ hS (.inr (.inr hb))
    rw [Option.isNone_iff_eq_none.mp hp] at hm1
    cases hm1
  have some_ne : ∀ p, (m1.dmem.get? p).isSome → ¬ (m1.dmem.get? p).isNone := fun p hp hn ↦ by
    rw [Option.isNone_iff_eq_none.mp hn] at hp
    cases hp
  -- A byte that the call may take is in its footprint.
  have out : ∀ p, Source σ m (Freed V E Gv) p → σ.own p ∨ (m.dmem.get? p).isNone ∨
      V.Writes E m.dmem p ∨ InRegions Gv p := by
    rintro p (hp | hp | ⟨b, hb | hb, hp⟩)
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inr ⟨b, hb, hp⟩))
    · exact .inr (.inr (.inl (hV.lines_writes b hb p hp)))
  have src2 : ∀ p, σ2.own p → Source σ m (Freed V E Gv) p := fun p hp ↦ by
    rcases hown p hp with hp | hp | hp
    · exact h.own p hp
    · exact unm p hp
    · exact (hF p hp).1
  -- The run leaves a dispatch's bytes and `TABLE`'s, and the runtime takes none.
  have hbk : ∀ p, V.Bytes E1 m1.dmem p → ¬ (R p ∨ σ1.own p ∨ InRegions F p ∨ (m1.dmem.get? p).isNone) := by
    rintro p hp (hx | hx | hx | hx)
    · exact (hc p hx).2.2 hp
    · exact (h.bytes p hp).1 hx
    · exact (hF p hx).2.1 hp
    · exact some_ne p (hW.bytes_mapped h.state hp) hx
  have htk : ∀ p, TableMem dt1 p → ¬ (R p ∨ σ1.own p ∨ InRegions F p ∨ (m1.dmem.get? p).isNone) := by
    rintro p hp (hx | hx | hx | hx)
    · exact (hc p hx).2.1 hp
    · exact (table_byte h.table hla1 hp).2 hx
    · exact (hF p hx).2.2 hp
    · exact some_ne p (table_byte h.table hla1 hp).1 hx
  have hrd : ∀ q, V.Reads E1 m1.dmem q → m'.dmem.get? q = m1.dmem.get? q := fun q hq ↦ hso q (hbk q (.inl hq))
  have hb := fun p ↦ hV.bytes_congr hrd p
  have hw := fun p ↦ hV.writes_congr hrd p
  have h0 : ∀ b : HeapBlock, 0 < b.2 → InRange b.1 b.2 b.1 := fun b hpos ↦ by
    unfold InRange
    rw [BitVec.sub_self]
    exact hpos
  have hpos : ∀ b ∈ σ1.live, 0 < b.2 := fun b hx ↦ (hla1.2.2 b hx).2.2.2.2.1
  exact
    { post := by
        refine ⟨hs, hrt.1, hrt.2.1, fun p hp ↦ (hso p fun hx ↦ ?_).trans (hsame p hp), fun p hp ↦ ?_, hrt.2.2⟩
        · have fin : ¬ Source σ m (Freed V E Gv) p := fun hx ↦ by
            rcases out p hx with hx | hx | hx | hx
            · exact hp (.inl hx)
            · exact hp (.inr (.inr (.inr hx)))
            · exact hp (.inr (.inr (.inl (.inr (.inl hx)))))
            · exact hp (.inr (.inr (.inl (.inr (.inr (.inr hx))))))
          rcases hx with hx | hx | hx | hx
          · rcases (hR p hx).2 with hx | hx
            · exact hp (.inr (.inr (.inl (.inl hx))))
            · exact hp (.inr (.inl hx))
          · exact fin (h.own p hx)
          · exact fin (hF p hx).1
          · exact fin (unm p hx)
        · rcases out p (src2 p hp) with hx | hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inr (.inl hx)))
          · exact .inr (.inr (.inr (.inr (.inr hx))))
      workers := ⟨(congrFun hthr.1 0).trans h.workers.1, fun hu ↦
        ⟨⟨hthr.1.trans (h.workers.2 hu).1.1, hthr.2.trans (h.workers.2 hu).1.2⟩, fun hx ↦
          (h.workers.2 hu).2 ((hV.uninit_iff hrd).mp hx)⟩⟩
      own := src2
      live := fun b hx ↦ h.live b (hsub b hx)
      keeps := fun b hx hn ↦ hkeep b (h.keeps b hx hn) fun hf ↦ hn (hFg b hf hx)
      out := hout
      df := hdf
      hole := HoleKept.trans h.hole hhole
      table := by
        refine table_swap (σ := σ1) (ProverX64V3Clmul.Hints.DlogTableAt.of_agree h.table hk fun p hp ↦
          hso p (htk p hp)) (fun p hp ho ↦ ?_) fun b hx ht ↦ hkeep b hx fun hf ↦ ?_
        · exact htk p hp (.inr ((hown p ho).imp_right Or.symm))
        · have hp0 := hpos b hx
          have ht0 := ht 0 hp0
          rw [show b.1 + BitVec.ofNat 64 0 = b.1 from BitVec.add_zero _] at ht0
          exact (hF b.1 ⟨b, hf, h0 b hp0⟩).2.2 ht0
      step := h.step
      tableSrc := h.tableSrc
      tableOff := fun p hp ↦ ⟨fun hx ↦ (h.tableOff p hp).1 ((hb p).mp hx), fun hx ↦ (houtO p hx).2 hp⟩
      state := by
        refine hV.state_keep (hW.state_step h.state hthr
          ⟨hrt.2.1.1, hrt.2.1.2.1, fun b hb ↦ hla1.2.2 b (hsub b hb)⟩ (fun q hq ho ↦ ?_)
          (fun b hb hn ↦ absurd (hsub b hb) hn) fun b hx hy ↦ hkeep b hx fun hf ↦ ?_) hrd hk hhole hrt.2.1
        · exact hbk q (.inl hq) (.inr ((hown q ho).imp_right Or.symm))
        · rcases hy with ⟨q, hq, hin⟩ | hy
          · exact (hF q ⟨b, hf, hin⟩).2.1 (.inl hq)
          · have hin := h0 b (hpos b hx)
            exact (hF b.1 ⟨b, hf, hin⟩).2.1 (.inr (hV.lines_writes b hy _ hin))
      on := h.on
      threads := h.threads
      bytes := fun p hp ↦ by
        have hp1 := (hb p).mp hp
        exact ⟨fun ho ↦ hbk p hp1 (.inr ((hown p ho).imp_right Or.symm)), fun hx ↦ (houtO p hx).1 hp1,
          (h.bytes p hp1).2.2⟩
      writes := fun p hp ↦ h.writes p ((hw p).mp hp)
      lines := fun b hx hl ↦ by
        have hin := h0 b (hout.2 b hx).1
        exact (houtO b.1 ⟨b, hx, hin⟩).1 (.inr (hV.lines_writes b hl _ hin))
      lineSrc := h.lineSrc
      same := h.same }

#guard_axioms poolSwaps
#guard_axioms Leaves.widen
#guard_axioms Leaves.free

end

end ProverAsm.Contract.Prove.Form
