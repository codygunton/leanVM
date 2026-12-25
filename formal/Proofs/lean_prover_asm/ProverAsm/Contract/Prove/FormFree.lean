module

public import ProverAsm.Contract.Prove.FormStep
public import ProverAsm.Layout.FillJob.Inv
public import ProverAsm.Runtime.DispatchRt

/-!
# `Leaves` across a run that gives blocks back

A function of the one form (`Form.lean`) may free blocks it was given, or that a callee handed out, with no dispatch.
The runtime's state then changes, and the pool's must hold at the new one.

* `EnvVocab.Swaps`: the pool's state with the runtime in another state, which owns none of the bytes that a dispatch
  reads and keeps the blocks that hold them and the scratches' lines; every byte of a dispatch is data memory.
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
- `state_swap`: the pool's state holds with the runtime at `σ'`, which owns no byte a dispatch reads, has no new live
  block, and keeps the live blocks that hold such a byte and the scratches' lines. -/
structure EnvVocab.Swaps [Kraken.Labels] (V : EnvVocab) : Prop where
  bytes_mapped : ∀ {E : V.Env} {σ : RtState} {d : DataMem} {p : BitVec 64}, V.State E σ d → V.Bytes E d p →
    (d.get? p).isSome
  state_swap : ∀ {E : V.Env} {σ σ' : RtState} {d : DataMem}, V.State E σ d →
    (∀ q, V.Reads E d q → ¬ σ'.own q) → (∀ b ∈ σ'.live, b ∈ σ.live) →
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

private theorem ready_swap {m : MachineData}
    (h : ProveState σ E.T E.pool E.wp E.cell E.tb E.sc m)
    (hno : ∀ q, EnvReads E.T E.pool E.wp E.cell E.tb E.sc m.dmem q → ¬ σ'.own q) (hsub : ∀ b ∈ σ'.live, b ∈ σ.live)
    (hkeep : ∀ b ∈ σ.live, ((∃ q, EnvReads E.T E.pool E.wp E.cell E.tb E.sc m.dmem q ∧ InRange b.1 b.2 q) ∨
      b ∈ E.sc.blocks E.T) → b ∈ σ'.live) : ProveState σ' E.T E.pool E.wp E.cell E.tb E.sc m := by
  obtain ⟨htb, hpr, hin, hg, hrs, hap, hhu, hmap⟩ := h
  refine ⟨htb, PoolReady.of_agree_lines hpr (fun _ h ↦ h) (fun _ _ _ ↦ rfl)
      (fun i hi _ hb ↦ hkeep _ hb (.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)))
      (fun b hb ⟨q, hin, hq⟩ ↦ hkeep b hb (.inl ⟨q, .inl (.inl (.inl (.inl hq))), hin⟩))
      (fun q hq ho ↦ absurd ho (hno q (.inl (.inl (hq.elim (fun h ↦ .inl (.inl h)) .inr))))), hin,
    tables_swap hg (fun q hq ↦ hno q (.inl (.inr (.inr (.inl hq))))) (fun b hb h0 hl ↦
      hkeep b hl (.inl ⟨b.1, .inl (.inr (.inr (.inr (.inl ⟨b, hb, ?_⟩)))), ?_⟩)),
    fun r hr ↦ ⟨(hrs r hr).1, fun i hi ↦
      ⟨hno _ (.inl (.inr (.inr (.inr (.inr ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩))))), ((hrs r hr).2 i hi).2⟩⟩,
    fun r hr b hb ↦ hap r hr b (hsub b hb), hhu, hmap⟩ <;>
  · unfold InRange
    rw [BitVec.sub_self]
    exact h0

private theorem uninit_swap {T : Nat} {m : MachineData}
    (h : ProveStateUninit σ T E.cell E.tb E.sc m)
    (hno : ∀ q, ProveUninitReads E.cell E.tb E.sc m.dmem q → ¬ σ'.own q) (hsub : ∀ b ∈ σ'.live, b ∈ σ.live)
    (hkeep : ∀ b ∈ σ.live, ((∃ q, ProveUninitReads E.cell E.tb E.sc m.dmem q ∧ InRange b.1 b.2 q) ∨
      b ∈ E.sc.blocks 1) → b ∈ σ'.live) : ProveStateUninit σ' T E.cell E.tb E.sc m := by
  obtain ⟨htb, htopo, ⟨h1, h2, h3, h4, h5, h6, h7, h8, htl, hcg⟩, hnw, hga, hin, hg, hro, hap, hhu, hmap⟩ := h
  refine ⟨htb, htopo, ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun i hi ↦ ?_, hcg⟩, hnw, hga, hin,
    tables_swap hg (fun q hq ↦ hno q (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))
      (fun b hb h0 hl ↦ hkeep b hl (.inl ⟨b.1, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, hb, ?_⟩))))))),
        ?_⟩)),
    fun r hr ↦ ⟨(hro r hr).1, fun i hi ↦
      hno _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩))))))))⟩,
    fun r hr b hb ↦ hap r hr b (hsub b hb), hhu, hmap⟩
  · obtain ⟨hsa, hlv, hdj, hno'⟩ := htl i hi
    exact ⟨hsa, fun h0 ↦ hkeep _ (hlv h0) (.inr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)), hdj,
      fun p hp ↦ ⟨hno p (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_flatMap.mpr
        ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hp⟩)))))), (hno' p hp).2⟩⟩
  all_goals
    unfold InRange
    rw [BitVec.sub_self]
    exact h0

/-- With one worker, what a dispatch reads is what it reads of a pool that is not set up. -/
private theorem uninit_reads {q : BitVec 64} (hT : E.T = 1)
    (hq : EnvReads E.T E.pool E.wp E.cell E.tb E.sc d q) : ProveUninitReads E.cell E.tb E.sc d q := by
  rw [hT] at hq
  rcases hq with (((hq | hq | hq | hq | hq) | ⟨i, hi, hq⟩) | hq | hq | hq | hq) | hq
  · exact absurd hq.1 (by decide)
  · exact .inl (Nat.lt_of_lt_of_le hq (by decide))
  · exact .inr (.inl (Nat.lt_of_lt_of_le hq (by decide)))
  · exact .inr (.inr (.inr (.inl hq)))
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_flatMap.mpr
      ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩)))))
  · exact .inr (.inr (.inr (.inr (.inl hq))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq)))))))
  · exact hq

omit [Kraken.Labels] in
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

end

/-- **`Swaps` holds of this line's words.** -/
theorem poolSwaps [Kraken.Labels] (I : PoolEnv → Nat → MachineData → Prop) : (poolVocab I).Swaps where
  bytes_mapped {E σ d p} hst hp := by
    have hrd : ∀ q, EnvReads (PoolEnv.T E) (PoolEnv.pool E) (PoolEnv.wp E) (PoolEnv.cell E) (PoolEnv.tb E)
        (PoolEnv.sc E) d q → (d.get? q).isSome := fun q hq ↦ by
      rcases hst { regs := {}, dmem := d } rfl with ⟨-, h⟩ | ⟨hT, h⟩
      · exact h.2.2.2.2.2.2.2 q hq
      · exact h.2.2.2.2.2.2.2.2.2.2 q (uninit_reads hT hq)
    rcases hp with hp | hp | hp | hp | hp | hp
    · exact hrd p hp
    · exact hrd p (.inr (.inl hp))
    · exact hrd p (.inr (.inr (.inl hp)))
    · exact hrd p (.inl (.inl (.inl (.inl hp))))
    · rcases hst { regs := {}, dmem := d } rfl with ⟨-, h⟩ | ⟨hT, h⟩
      · exact scratch_mapped h.2.1.1.2.2.2.1 hp
      · rw [hT] at hp
        exact scratch_mapped h.2.2.1.2.2.2.2.2.2.2.2.1 hp
    · exact hrd p (.inl (.inr (.inl hp)))
  state_swap {E σ σ' d} hst hno hsub hkeep m hm := by
    subst hm
    rcases hst m rfl with ⟨hT, h⟩ | ⟨hT, h⟩
    · exact .inl ⟨hT, ready_swap h hno hsub hkeep⟩
    · exact .inr ⟨hT, uninit_swap h (fun q hq ↦ hno q (.inr hq)) hsub fun b hb hx ↦ hkeep b hb (hx.imp
        (fun ⟨q, hq, hin⟩ ↦ ⟨q, .inr hq, hin⟩) fun hx ↦ by
          show b ∈ (PoolEnv.sc E).blocks (PoolEnv.T E)
          rw [hT]
          exact hx)⟩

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
      post := ⟨h1, h2, h3, fun p hp ↦ h4 p fun hx ↦ hp (hx.imp_right fun hx ↦ hx.imp_right fun hx ↦ hx.imp_left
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
dispatch: it writes the function's own bytes `R` (clean, of its stack or of `W`), the runtime's memory, `F` and what was
unmapped; the runtime takes only unmapped memory and `F`; the live blocks but `F` stay live and there is no new one.
`F`'s bytes are ones the call may take, none a dispatch's or `TABLE`'s, and a block of `F` that was live at the entry is
one the call may free. The blocks handed out are now `bl'`: live, from what the call may hand out, off the dispatches'
bytes and `TABLE`'s. -/
theorem Leaves.free (hV : V.Laws) (hW : V.Swaps) (h : Leaves V rt S σ σ1 E E1 dt dt1 W Gv bl m m1)
    {m' : MachineData} {R : BitVec 64 → Prop} {F bl' : List HeapBlock}
    (hso : SameOutside m1.dmem m'.dmem fun p ↦ R p ∨ σ1.own p ∨ InRegions F p ∨ (m1.dmem.get? p).isNone)
    (hk : Kept m1.dmem m'.dmem) (hs : Saved m m') (hdf : m'.df = false) (hhole : HoleKept m1 m')
    (hrt : rt.Inv σ2 m'.dmem ∧ LiveApart σ2 m'.dmem ∧ GotSlots σ2 m'.dmem)
    (hR : ∀ p, R p → Clean V E σ dt Gv m p ∧ (W p ∨ scratch m S p))
    (hF : ∀ p, InRegions F p → Source σ m (Freed V E Gv) p ∧ ¬ V.Bytes E1 m1.dmem p ∧ ¬ TableMem dt1 p)
    (hFg : ∀ b ∈ F, b ∈ σ.live → Freed V E Gv b)
    (hown : ∀ p, σ2.own p → σ1.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions F p)
    (hsub : ∀ b ∈ σ2.live, b ∈ σ1.live) (hkeep : ∀ b ∈ σ1.live, b ∉ F → b ∈ σ2.live)
    (hout : bl'.Nodup ∧ ∀ b ∈ bl', 0 < b.2 ∧ b ∈ σ2.live ∧
      ∀ i < b.2, Source σ m (Freed V E Gv) (b.1 + BitVec.ofNat 64 i))
    (houtO : ∀ p, InRegions bl' p → ¬ V.Bytes E1 m1.dmem p ∧ ¬ TableMem dt1 p) :
    Leaves V rt S σ σ2 E E1 dt dt1 W Gv bl' m m' := by
  obtain ⟨hsv1, -, hla1, hsame, -, -⟩ := h.post
  have hc := fun p hp ↦ h.clean hV (hR p hp).1
  have unm : ∀ p, (m1.dmem.get? p).isNone → (m.dmem.get? p).isNone := fun p hp ↦ by
    rw [Option.isNone_iff_eq_none] at hp ⊢
    by_contra hne
    have := hsv1.2 p (Option.isSome_iff_ne_none.mpr hne)
    rw [hp] at this
    cases this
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
    · exact .inr (.inl (unm p hp))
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
          · exact hp (.inr (.inr (.inr (unm p hx))))
        · rcases out p (src2 p hp) with hx | hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact .inr (.inr (.inr (.inl hx)))
          · exact .inr (.inr (.inr (.inr (.inr hx))))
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
        refine hV.state_keep (hW.state_swap h.state (fun q hq ho ↦ ?_) hsub fun b hx hy ↦ hkeep b hx fun hf ↦ ?_)
          hrd hk hhole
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
