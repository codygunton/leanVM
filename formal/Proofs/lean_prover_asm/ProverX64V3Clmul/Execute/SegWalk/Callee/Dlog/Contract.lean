module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
public import ProverX64V3Clmul.Execute.SegWalk.OnStep
public import ProverX64V3Clmul.Execute.SegWalk.Glue

/-!
# `bounded_dlog` on a segment's machine (x86-64)

`BitDecomposeExp` and `DigitDecomposeExp` call `bounded_dlog(out, x, nbits)` (`Hints.DlogSpec`)
with `out` a frame slot of 32 bytes. The call writes `out` and may build `TABLE`; it leaves the
segment's machine. `boundedDlog_seg` states that call on the segment's machine: from `SegCallPre`
with `out` apart from the machine and `TABLE`, it returns with `SegCallPost` of the same machine,
`out` holding `boundedDlog x nbits` (`DlogOut`), or stops.

The `TABLE` step is generic (`SegOn.post_of_table`): a call whose runtime postcondition writes only
`out` and `TABLE`'s memory, `TABLE` held after and its new blocks handed out, returns with
`SegCallPost` of the same machine (`SegHeld.agreeT`). `GPow::find` on the segment's machine is the
same step.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- **`bounded_dlog`'s result `r` at `out`**: the tag word, and the `u128` at `16` for `Some`. -/
def DlogOut (d : DataMem) (out : BitVec 64) (r : Option Nat) : Prop :=
  WordAt d out 8 (if r.isSome then 1 else 0) ∧ ∀ k, r = some k → WordAt d (out + 16#64) 16 k

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr} {m m' : MachineData}

omit [Kraken.Labels] in
/-- **A g-power table's blocks are not empty**: the strides' (capacity not zero), the indices'
(of a power of two of slots). -/
theorem gpowBlocks_pos {d : DataMem} {a : BitVec 64} {x : GPowHdr} {t : GPow}
    (hG : GPowAt d a x t) (hinv : t.Inv) : ∀ b ∈ x.blocks t, 0 < b.2 := by
  obtain ⟨e1, -, hs1⟩ := hinv.index_wf.pow
  obtain ⟨e2, -, hs2⟩ := hinv.coarse_wf.pow
  have hcap : x.cap.toNat ≠ 0 := fun h0 ↦ hG.2.1 (BitVec.eq_of_toNat_eq (by simp [h0]))
  have p1 := Nat.two_pow_pos e1
  have p2 := Nat.two_pow_pos e2
  intro b hb
  simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.mem_cons,
    List.nil_append, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- **The machine's regions are not empty.** -/
theorem SegHeld.regions_pos {d : DataMem} (H : SegHeld σ d sa h s pg pgt ga n gh tb) :
    ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, 0 < r.2 := by
  intro r hr
  simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | rfl | rfl | ((hr | hr) | hr)
  · show 0 < segBytes; decide
  · show 0 < gpowBytes; decide
  · show 0 < 8 * n; have := H.pagesPos; omega
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    show 0 < cellBytes * pageCells; decide
  · exact H.pos r hr
  · exact gpowBlocks_pos H.gpow H.inv r hr

/-- **A region off `TABLE` before a call stays off it**: not wrapping, not empty, data memory,
none of it the runtime's, it is apart from the blocks the call hands out for `TABLE`. -/
theorem off_table_built {tb' : Option GPowHdr} (hts : TableStep tb tb')
    (htab : DlogTableAt σ' m'.dmem tb')
    (hhand : ∀ b ∈ tableNew tb tb', Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) {x : Region}
    (hxnw : NoWrap x.1 x.2) (hxpos : 0 < x.2) (hm : Mapped m.dmem x.1 x.2)
    (hown : ∀ p, InRange x.1 x.2 p → ¬ σ.own p) (hold : OffTable tb [x]) : OffTable tb' [x] := by
  intro r hr
  rw [List.mem_singleton.1 hr]
  obtain ⟨hT, hB⟩ := hold x List.mem_cons_self
  refine ⟨hT, fun y hy b hb ↦ ?_⟩
  cases htb : tb with
  | some z =>
    have e : tb' = tb := hts (by rw [htb]; rfl)
    rw [e] at hy
    exact hB y hy b hb
  | none =>
    have hbn : b ∈ tableNew tb tb' := by rw [htb, hy]; exact hb
    have hd := hhand b hbn
    have hTB := htab
    rw [hy] at hTB
    exact apart_of_bytes hxnw hd.2.1 hxpos (tableBlocks_pos hTB.2.2.2.2.2.1 b hb)
      fun p hpx hpb ↦ by
        rcases (handed_byte hd hpb).1 with h1 | h1 | h1
        · exact hown p hpx h1
        · exact not_isNone_of_isSome (mapped_byte hm hpx) h1
        · exact h1

/-- **`TABLE`'s memory after a call is off the machine's footprint** but `TABLE` itself: the old
table's blocks, or blocks the call handed out. -/
theorem SegOn.not_table_built (O : SegOn rt S σ sa h s pg pgt ga n gh tb m) {tb' : Option GPowHdr}
    (hts : TableStep tb tb')
    (hhand : ∀ b ∈ tableNew tb tb', Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) {p : BitVec 64}
    (hp : InRegions (segRegions sa ga pgt n pg h gh s.mem.g) p ∨ ∃ c ∈ emptyCtrls h, InRange c 16 p)
    : ¬ TableMem tb' p := by
  have H := O.held
  have hfoot : Foot sa h s pg pgt ga n gh tb p := hp.elim .inl fun h ↦ .inr (.inr h)
  obtain ⟨hno, -, hmap⟩ := O.foot hfoot
  -- `p` in a region `x` off `TABLE`.
  obtain ⟨x, hxnw, hoff, hpx⟩ : ∃ x : Region, NoWrap x.1 x.2 ∧ OffTable tb [x] ∧ InRange x.1 x.2 p := by
    rcases hp with ⟨r, hr, hpr⟩ | ⟨c, hc, hpc⟩
    · exact ⟨r, H.disj.1 r hr, fun _ hq ↦ by rw [List.mem_singleton.1 hq]; exact H.offTable r hr,
        hpr⟩
    · exact ⟨(c, 16), (H.empty c hc).1, (H.empty c hc).2.2.2.2.2.1, hpc⟩
  obtain ⟨hTA, hTB⟩ := hoff x List.mem_cons_self
  rintro (hT | ⟨y, hy, b, hb, hpb⟩)
  · exact not_inRange_of_apart' hxnw H.table.2.1 hTA hpx hT
  · cases htb : tb with
    | some z =>
      have e : tb' = tb := hts (by rw [htb]; rfl)
      rw [e] at hy
      have hT := H.table
      rw [hy] at hT
      exact not_inRange_of_apart' hxnw (hT.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb))
        (hTB y hy b hb) hpx hpb
    | none =>
      have hbn : b ∈ tableNew tb tb' := by rw [htb, hy]; exact hb
      rcases (handed_byte (hhand b hbn) hpb).1 with h1 | h1 | h1
      · exact hno h1
      · exact not_isNone_of_isSome hmap h1
      · exact h1

/-- **The machine's regions are data memory.** -/
theorem SegHeld.regions_mapped {d : DataMem} (H : SegHeld σ d sa h s pg pgt ga n gh tb) :
    ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Mapped d r.1 r.2 := by
  intro r hr
  by_cases hf : r ∈ (sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n
  · exact H.mapped r hf
  · have : r ∈ h.blocks ∨ r ∈ gh.blocks s.mem.g := by
      simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append] at hr hf
      tauto
    rcases this with hb | hb
    · exact (H.live r hb).2.1
    · exact (H.gLive r hb).2.1

/-- **A call that writes `out` and builds `TABLE`, the machine left**: `SegCallPost` with the
machine unchanged and `W` the `k` bytes of `out`, from the call's runtime postcondition (writes in
`out` and `TABLE`'s memory), `out` apart from the machine's regions and static groups and not the
runtime's after, `TABLE` held after and its new blocks handed out. -/
theorem SegOn.post_of_table (O : SegOn rt S σ sa h s pg pgt ga n gh tb m) {out : BitVec 64}
    {k : Nat} {x : GPowHdr} {ret : SegHdrs → MachineData → Prop} (hnwO : NoWrap out k)
    (hreg : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart out k r.1 r.2)
    (hemp : ∀ c ∈ emptyCtrls h, Apart out k c 16)
    (hrp : RtPost rt S σ σ' (fun p ↦ InRange out k p ∨ TableMem (some x) p) m m')
    (hdf : m'.df = false) (hno : NotOwned σ' [(out, k)])
    (htab : DlogTableAt σ' m'.dmem (some x)) (hts : TableStep tb (some x))
    (hswap : LiveSwap σ σ' [] (tableNew tb (some x)))
    (hhand : HandedAll S σ σ' m m' (tableNew tb (some x))) (hret : ret h m') :
    SegCallPost rt S σ sa h s pg pgt ga n gh tb s (InRange out k) ret m m' := by
  have H := O.held
  have hF := KeccakGkr.Frame.of_post hrp
  -- `out` is off the footprint but `TABLE`.
  have hout : ∀ p, InRange out k p → ¬ (InRegions (segRegions sa ga pgt n pg h gh s.mem.g) p ∨
      ∃ c ∈ emptyCtrls h, InRange c 16 p) := by
    rintro p hp (⟨r, hr, hpr⟩ | ⟨c, hc, hpc⟩)
    · exact not_inRange_of_apart' hnwO (H.disj.1 r hr) (hreg r hr) hp hpr
    · exact not_inRange_of_apart' hnwO (H.empty c hc).1 (hemp c hc) hp hpc
  -- What the runtime owns after: what it owned or what was unmapped.
  have hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone := fun p ho ↦ by
    rcases hrp.2.2.2.2.1 p ho with h1 | h1 | (h1 | hT)
    · exact .inl h1
    · exact .inr h1
    · exact absurd ho (hno p ⟨_, List.mem_singleton_self _, h1⟩)
    · rcases hT with hT | ⟨g, hg, b, hb, hpb⟩
      · exact absurd ho (htab.2.2.1 p ⟨_, List.mem_singleton_self _, hT⟩)
      · cases hg
        exact absurd ho (not_own_of_live hrp.2.2.1 (htab.2.2.2.2.2.2.2.1 b hb).1 hpb)
  have hlive : ∀ b ∈ σ.live, b ∈ σ'.live := fun b hb ↦ (hswap b).2 (.inl ⟨hb, by simp⟩)
  have H1 : SegHeld σ' m.dmem sa h s pg pgt ga n gh tb := H.of_rt hlive fun p hp ho ↦
    (hown p ho).resolve_right fun hu ↦ not_isNone_of_isSome (O.foot hp).2.2 hu
  -- `TABLE` after is off the machine's regions, its static groups and the vtable's word.
  have hoff : OffTable (some x) (segRegions sa ga pgt n pg h gh s.mem.g) := fun r hr ↦
    off_table_built hts htab hhand (H.disj.1 r hr) (H.regions_pos r hr) (H.regions_mapped r hr)
      (fun p hp ↦ H.notOwned p ⟨r, hr, hp⟩)
      (fun _ hq ↦ by rw [List.mem_singleton.1 hq]; exact H.offTable r hr) r List.mem_cons_self
  have hoffE : ∀ c ∈ emptyCtrls h, OffTable (some x) [(c, 16)] := fun c hc ↦ by
    obtain ⟨hnw, hm, ho, -, -, hot, -⟩ := H.empty c hc
    exact off_table_built hts htab hhand hnw (Nat.succ_pos 15) hm
      (fun p hp ↦ ho p ⟨_, List.mem_singleton_self _, hp⟩) hot
  have hvt : OffTable (some x) [(addrOf vtableLabel + 32#64, 8)] := by
    obtain ⟨⟨hw, hnw⟩, -, -, hvo⟩ : VtableAt m.dmem ∧ ConstArea σ m S (addrOf vtableLabel + 32#64) 8 :=
      ⟨O.vtable.1, O.vtable.2⟩
    exact off_table_built hts htab hhand hnw (Nat.succ_pos 7) hw.1
      (fun p hp ↦ by have := hvo _ (show (p - (addrOf vtableLabel + 32#64)).toNat < 8 from hp)
                     rwa [base_off] at this) H.vtableOff
  have H2 := H1.agreeT hF.1 (fun p hp ↦ O.foot_same hrp (hp.elim .inl fun h ↦ .inr (.inr h))
    fun hG ↦ hG.elim (fun h ↦ hout p h hp) (O.not_table_built hts hhand hp)) htab hoff hoffE hvt
  refine ⟨hdf, σ', h, some x, KeccakGkr.RtPost.of_frame hrp.1.1 (hF.mono (fun _ h ↦ h)
      fun _ h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)) fun _ h ↦ h,
    fun p ho ↦ (hown p ho).elim .inl fun h ↦ .inr (.inl h), H2, rfl, hts, fun b ↦ ?_,
    fun b hb ↦ .inl hb, fun b hb ↦ ?_, fun c hc ↦ hc, hret⟩
  · rw [hswap b]
    simp only [List.not_mem_nil, not_false_eq_true, and_true, List.mem_append]
    constructor
    · rintro (h1 | h1)
      · by_cases hb : b ∈ h.blocks
        · exact .inr (.inl hb)
        · exact .inl ⟨h1, hb⟩
      · exact .inr (.inr h1)
    · rintro (⟨h1, -⟩ | h1 | h1)
      · exact .inl h1
      · exact .inl (H.live b h1).1
      · exact .inr h1
  · obtain ⟨h1, h2, h3⟩ := hhand b hb
    exact ⟨h1, h2, fun i hi ↦ ⟨(h3 i hi).1.imp_right (Or.imp_right False.elim), (h3 i hi).2⟩⟩

end

public section

/-- **`bounded_dlog` on the segment's machine** (`bounded_dlog(out, x, nbits)`, RDI `out`, RSI
`x`, EDX `nbits`): `out`'s 32 bytes off the machine and `TABLE` (`HeapOk`: data memory not the
runtime's, apart from the stack); it returns with the machine unchanged, `out` holding
`boundedDlog x nbits`, memory changed only in `out` and `TABLE`'s, or it stops. -/
theorem boundedDlog_seg [Host] {rt : Runtime} {S : Nat} (hD : DlogSpec rt S) :
    ∀ σ sa h (s : SegMem GPow) pg pgt ga n gh tb, SpecOrStop (Kraken.label! boundedDlogLabel)
      (fun m ↦ SegCallPre rt (S + dlogFrame) σ sa h s pg pgt ga n gh tb m ∧
        HeapOk σ m (S + dlogFrame) (reg m .rdi, 32) [] ∧ OffTable tb [(reg m .rdi, 32)] ∧
        (∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart (reg m .rdi) 32 r.1 r.2) ∧
        ∀ c ∈ emptyCtrls h, Apart (reg m .rdi) 32 c 16)
      (fun m m' ↦ SegCallPost rt (S + dlogFrame) σ sa h s pg pgt ga n gh tb s
        (InRange (reg m .rdi) 32) (fun h' m' ↦ h' = h ∧ DlogOut m'.dmem (reg m .rdi)
          (ProverAsm.Model.Hints.boundedDlog ⟨UInt64.ofBitVec (reg m .rsi)⟩
            ((reg m .rdx).setWidth 32).toNat)) m m') := by
  intro σ sa h s pg pgt ga n gh tb m ⟨P, hok, hoT, hreg, hemp⟩
  have O := P.toSegOn
  have hpre : DlogPre rt S σ tb m := ⟨O.rt, O.df, P.align, O.consts, hok, hoT, O.held.table,
    O.tableOff.1, O.vtable.1, O.vtable.2, O.constsOff, O.tableOff.2⟩
  refine (hD σ tb m hpre).mono fun st hst ↦ ?_
  rcases hst with ⟨hpc, hrsp, hpost⟩ | hstop
  · obtain ⟨hdf, σ', x, hrp, htab, hts, hswap, hhand, hno, hw0, -, hwk⟩ := hpost
    exact .inl ⟨hpc, hrsp, O.post_of_table (hok.2.2.1.1 _ (List.mem_cons_of_mem _
      List.mem_cons_self)) hreg hemp hrp hdf hno htab hts hswap hhand ⟨rfl, hw0, hwk.1⟩⟩
  · exact .inr hstop

end

end ProverX64V3Clmul.Execute.SegWalk
