module

public import ProverAsm.Bus.X64.Balance.Build.Grow
public import ProverAsm.Bus.X64.Balance.Build.Terms

/-!
# `prove_balance`'s call of `push_terms` (1109 to 1119)

For coordinate `i` of a block the code copies weight `i` to `272(%rsp)` and calls `push_terms` on the coordinate, the
copy, the columns' count, the terms' `Vec` at `1392(%rsp)` and the constant part at `2080(%rsp)`. The coordinate has
height at most `1`, so the callee's stack is `112` bytes more than for an atom. After the return the terms and the
constant part are the model's after `i + 1` coordinates (`termsAt_succ`), the terms' buffer the old one or a new one.

- `StateB.swap`: the state's facts across a call that may replace the newest block of `L`;
- `ptPre`: `push_terms`' precondition; `e1109_1119`, `step_c1109`: the call;
- `coords_run`: the coordinates' loop, from its head to the block's push.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.LeafProveBalance (code)
open ProverAsm.Transcript.X64Tier (LimbsAt)

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sr Sp : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}
  {V : BlkV} {i : Nat}

/-- **The state's facts across a runtime call that may replace the newest block** `old` of `L` by `new`: its gift `G`
the entry's stack or `old`'s bytes, of which the runtime takes only `old`'s; the other blocks live after it, their
bytes kept; `new` live, from the runtime's memory, unmapped memory or `old`, as each block live only after it is. -/
theorem StateB.swap (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {σ σ' : RtState} {old new : BitVec 64 × Nat}
    {L0 : List (BitVec 64 × Nat)} (hs : StateB rt σ0 m0 a σ (old :: L0) d1) {G : BitVec 64 → Prop}
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hG : ∀ p, G p → scratchRet m0 S p ∨ InRange old.1 old.2 p)
    (hGo : ∀ p, G p → σ'.own p → InRange old.1 old.2 p) (hliveK : ∀ x ∈ σ.live, x ≠ old → x ∈ σ'.live)
    (hliveN : ∀ x ∈ σ'.live, x ∈ σ.live ∨ ∀ q, InRange x.1 x.2 q →
      σ.own q ∨ (d1.dmem.get? q).isNone ∨ InRange old.1 old.2 q) (hn : 0 < new.2)
    (hnl : new ∈ σ'.live) (hnew : ∀ i < new.2, σ.own (new.1 + BitVec.ofNat 64 i) ∨
      (d1.dmem.get? (new.1 + BitVec.ofNat 64 i)).isNone ∨ InRange old.1 old.2 (new.1 + BitVec.ofNat 64 i)) :
    StateB rt σ0 m0 a σ' (new :: L0) d2 ∧ ∀ q, InBlk L0 q → d2.dmem.get? q = d1.dmem.get? q := by
  obtain ⟨hrt, hk0, hB, hin, hls⟩ := hs
  have hk := hpost.keep
  have hfr := hpost.2.2.2.1
  have hla := hpost.2.2.1
  obtain ⟨hap, hpL0⟩ := List.pairwise_cons.mp hB.1
  have hlive : ∀ x ∈ L0, x ∈ σ'.live := fun x hx =>
    hliveK x (hB.2 x (List.mem_cons_of_mem _ hx)).2.2 fun he => by
      have hxy := hap x hx
      have hpos := (hB.2 x (List.mem_cons_of_mem _ hx)).1
      rw [he] at hxy hpos
      unfold Apart at hxy
      omega
  have honw : NoWrap old.1 old.2 := (hB.2 old List.mem_cons_self).2.1.2.1
  have hosrc : ∀ q, InRange old.1 old.2 q → σ0.own q ∨ Unm m0 q := fun q hq =>
    (blk_byte hB (inBlk_of_range List.mem_cons_self honw hq)).1
  have hstk : ∀ p, scratchRet m0 S p → ¬(σ0.own p ∨ Unm m0 p) := fun p hp =>
    not_src (stack_entry h hp).1 (stack_entry h hp).2
  have hblk : ∀ q, InBlk L0 q → d2.dmem.get? q = d1.dmem.get? q := fun q hq => hfr q fun hc => by
    obtain ⟨hsq, hno, hmq⟩ := blk_byte hB (InBlk.of_append_right (L1 := [old]) hq)
    rcases hc with hc | hc | hc | hc
    · exact hno hc
    · exact hstk q (scratch_byte h hSr hd hc).2 hsq
    · rcases hG q hc with hc | hc
      · exact hstk q hc hsq
      · obtain ⟨y, hy, h3, h4⟩ := hq
        have hxy := hap y hy
        rw [inRange_iff honw] at hc
        unfold Apart at hxy
        omega
    · rw [Option.isNone_iff_eq_none.mp hc] at hmq
      cases hmq
  have hown : ∀ q, σ'.own q → σ0.own q ∨ Unm m0 q := fun q hq => by
    rcases hpost.2.2.2.2.1 q hq with h1 | h1 | h1
    · exact hrt.2.2 q h1
    · exact hk0.isNoneRt h1
    · exact hosrc q (hGo q h1 hq)
  have hne : ∀ x ∈ L0, new ≠ x := fun x hx he => by
    obtain ⟨hpos, ⟨hmx, hnwx, -⟩, hlx⟩ := hB.2 x (List.mem_cons_of_mem _ hx)
    have hb : InBlk L0 (x.1 + BitVec.ofNat 64 0) := inBlk_of hx hnwx hpos
    obtain ⟨-, hno, hmq⟩ := blk_byte hB (InBlk.of_append_right (L1 := [old]) hb)
    have h0 := hnew 0 hn
    rw [he] at h0
    rcases h0 with h0 | h0 | h0
    · exact hno h0
    · rw [Option.isNone_iff_eq_none.mp h0] at hmq
      cases hmq
    · have hxy := hap x hx
      rw [inRange_iff honw, BitVec.add_zero] at h0
      unfold Apart at hxy
      omega
  obtain ⟨hmapN, hnwN, -⟩ := hla.2.2 _ hnl
  refine ⟨⟨⟨hpost.2.1, ⟨hla, hrt.call hpost⟩, hown⟩, hk0.trans_rt hk (fun _ h => h) hrt.2.2,
    ⟨List.Pairwise.cons (fun x hx => pw_apart hla.2.1 hnl (hlive x hx) (hne x hx)) hpL0, fun x hx => ?_⟩,
    fun q hq => ?_, hls.step (fun b hb hb1 => hliveK b hb1 fun he =>
        Blocks.not_old (pre_rt h.toBalanceEntry) hB List.mem_cons_self (he ▸ hb)) fun b hb =>
      (hliveN b hb).imp_right fun hb q hq => ?_⟩, hblk⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨hn, ⟨hmapN, hnwN, fun i hi => ⟨?_, hla.1 _ hnl i hi⟩⟩, hnl⟩
      rcases hnew i hi with h1 | h1 | h1
      · exact hrt.2.2 _ h1
      · exact hk0.isNoneRt h1
      · exact hosrc _ h1
    · obtain ⟨hxn, ⟨hmx, hnwx, hsx⟩, -⟩ := hB.2 x (List.mem_cons_of_mem _ hx)
      exact ⟨hxn, ⟨fun i hi => by rw [hblk _ (inBlk_of hx hnwx hi)]; exact hmx i hi, hnwx,
        fun i hi => ⟨(hsx i hi).1, hla.1 x (hlive x hx) i hi⟩⟩, hlive x hx⟩
  · obtain ⟨hmq, hnq, hsq⟩ := input_byte h hq
    refine (hfr q fun hc => ?_).trans (hin q hq)
    rcases hc with hc | hc | hc | hc
    · exact entry_not_own hrt hmq hnq hc
    · exact hsq (scratch_byte h hSr hd hc).2
    · rcases hG q hc with hc | hc
      · exact hsq hc
      · exact not_src hmq hnq (hosrc q hc)
    · have := hk0.getRt hnq hmq
      rw [Option.isNone_iff_eq_none.mp hc] at this
      cases this
  · rcases hb q hq with h1 | h1 | h1
    · exact hrt.2.2 _ h1
    · exact hk0.isNoneRt h1
    · exact hosrc _ h1

omit [Host] in
/-- A coordinate of a list in memory. -/
theorem coordsAt_get {d : DataMem} : ∀ {p : BitVec 64} {cs : List ProverAsm.Model.Bus.Balance.Coord},
    CoordsAt d p cs → ∀ i (hi : i < cs.length), CoordAt d (p + BitVec.ofNat 64 (32 * i)) cs[i]
  | p, c :: cs, h, 0, _ => by
    rw [Nat.mul_zero, BitVec.add_zero]
    exact h.1
  | p, c :: cs, h, i + 1, hi => by
    have := coordsAt_get h.2 i (Nat.lt_of_succ_lt_succ hi)
    rw [off, add_lit_add, show 32 + 32 * i = 32 * (i + 1) by omega] at this
    exact this

/-- The coordinates of a side's blocks have height at most `1`. -/
theorem coord_height {s b : Nat} (hb : b < len a s) {c : ProverAsm.Model.Bus.Balance.Coord}
    (hc : c ∈ (blkOf a s b).coords) : (toLC c).height ≤ 1 := by
  refine height_sides a.L (bs := sideBs a s) ?_ _ (blkOf_mem hb) c hc
  rcases s with _ | _ | s
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- `push_terms`' call from `c1109 s`, back at `c1119 s`: the terms' `Vec` and the constant part its memory
results. -/
def call1109 (s : Nat) : CallB :=
  { B := c1119 s, p := 7, res := [], args := argsPT, clim := [(0, 1400, 1424), (0, 2088, 2112)], resM :=
    [(0, 1400, 1174), (0, 1408, 1175), (0, 1416, 1176), (0, 2088, 1260), (0, 2096, 1261), (0, 2104, 1262)] }

omit [Host] in
theorem walk1109 : ∀ s < 3, ∃ l1, run code jumpTargets cutsC (c1109 s).i (c1109 s).S = some [l1] ∧
    walkB (c1109 s) [.callTo (call1109 s)] [l1] = true ∧ leavesOk (w1109chk s) [l1] = true
  | 0, _ => by
    have h1 := w1109_0_ok; have h2 := w1109_chk0; rw [w1109_0] at h1 h2; exact ⟨_, w1109_0, h1, h2⟩
  | 1, _ => by
    have h1 := w1109_1_ok; have h2 := w1109_chk1; rw [w1109_1] at h1 h2; exact ⟨_, w1109_1, h1, h2⟩
  | 2, _ => by
    have h1 := w1109_2_ok; have h2 := w1109_chk2; rw [w1109_2] at h1 h2; exact ⟨_, w1109_2, h1, h2⟩
  | _ + 3, h => absurd h (by omega)

/-- **A frame range** from region offset `o`, above the callee's stack: off the callee's stack, none of the runtime's,
apart from the GOT slots, the entry's stack. -/
theorem frame_range (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d1 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {σ : RtState} (hrt : RtAt rt σ0 m0 σ d1) {o n : Nat}
    (ho8 : 8 ≤ o) (ho : o + n ≤ fsz + 8) :
    OffStack d1 Sr (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) n ∧
      (∀ i < n, ¬σ.own (off (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) i)) ∧
      GotApart (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) n ∧
      ∀ q, InRange (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) n q → scratchRet m0 S q := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  have hfz : fsz = 2464 := rfl
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  have hto : (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - fsz + o := by
    rw [toNat_add_ofNat _ _ (by rw [hlf]; omega), hlf]
  have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) n := by unfold NoWrap; rw [hto]; omega
  have hscr : ∀ q, InRange (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) n q → scratchRet m0 S q :=
    fun q hq => by
      rw [inRange_iff hnw] at hq
      obtain ⟨j, hj, rfl⟩ := addr_of_range hq.1 hq.2
      rw [add_lit_add]
      exact frame_scr h hS (by omega)
  refine ⟨⟨hnw, ?_⟩, fun i hi => ?_, fun l hl t ht hin => ?_, hscr⟩
  · unfold Apart
    rw [hd, toNat_sub_ofNat (by rw [hlf]; omega), hto, hlf]
    omega
  · have := hscr _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi)
    exact entry_not_own hrt (stack_entry h this).1 (stack_entry h this).2
  · exact (pre_rt h.toBalanceEntry).2.2.2.2.2 l hl t ht (hscr _ hin)

omit [Host] in
/-- A range off the entry's stack is off a callee's. -/
theorem offStack_callee [Kraken.Labels] (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d1 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {b : BitVec 64} {n : Nat} (hb : OffStack m0 S b n) :
    OffStack d1 Sr b n ∧ ∀ {o m : Nat}, 0 < m → 8 ≤ o → o + m ≤ fsz + 8 →
      Apart b n (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) m := by
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  have hfz : fsz = 2464 := rfl
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  have hls := toNat_sub_ofNat (x := rspOf m0) hS0
  obtain ⟨hnw, hap⟩ := hb
  unfold Apart at hap
  rw [hls] at hap
  refine ⟨⟨hnw, ?_⟩, fun {o m} hm ho8 ho => ?_⟩
  · unfold Apart
    rw [hd, toNat_sub_ofNat (by rw [hlf]; omega), hlf]
    omega
  · unfold Apart
    rw [toNat_add_ofNat _ _ (by rw [hlf]; omega), hlf]
    omega

omit [Host] in
/-- **`push_terms`' two tables at the entry**: their bytes are the entry's, off its stack, none of the runtime's,
apart from the GOT slots and from what the entry names. -/
theorem pt_tables [Kraken.Labels] (h : BalanceInputs rt S σ0 a m0) : ∀ t ∈ pushTermsRodata,
    0 < t.2 ∧ OffStack m0 S t.1 t.2 ∧ (∀ i < t.2, ¬σ0.own (off t.1 i)) ∧ GotApart t.1 t.2 ∧ Mapped m0.dmem t.1 t.2 ∧
      ∀ r ∈ preRs m0 a, Apart t.1 t.2 r.1 r.2 := by
  intro t ht
  simp only [pushTermsRodata, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · have hm := table_mem (t := pushTermsTable) (by simp [balanceRodata, pushTermsTable])
    have hlen : pushTermsTable.2.length = 16 := by decide
    rw [hlen] at hm
    obtain ⟨h1, h2, h3⟩ := h.regionsRo.2.1 _ hm
    refine ⟨by decide, h1, h2, h3, fun i hi => ?_, fun r hr => h.regionsRo.2.2 _ hm r (List.mem_append_left _ hr)⟩
    exact (table_byte h (t := pushTermsTable) (by simp [balanceRodata, pushTermsTable]) (by rw [hlen]; exact hi)).1
  · have hm := List.mem_singleton_self (jumpTableRegion pushTermsJT pushTermsArms)
    obtain ⟨h1, h2, h3⟩ := h.jumpRo.2.1 _ hm
    exact ⟨by decide, h1, h2, h3, h.jumpTable.1, fun r hr => h.jumpRo.2.2 _ hm r (List.mem_append_left _ hr)⟩

/-- **A table's bytes at a cut** are the entry's. -/
theorem pt_kept (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n)) {t : BitVec 64 × Nat} (ht : t ∈ pushTermsRodata)
    {i : Nat} (hi : i < t.2) :
    st.data.dmem.get? (t.1 + BitVec.ofNat 64 i) = m0.dmem.get? (t.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hpos, ⟨hnw, hst⟩, hown, -, hmap, hpre⟩ := pt_tables h t ht
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  have hns : ¬scratchRet m0 S (t.1 + BitVec.ofNat 64 i) := not_scratchRet hS0 hS1 hnw hst hi
  have hnr : ∀ r ∈ preRs m0 a, ¬InRange r.1 r.2 (t.1 + BitVec.ofNat 64 i) := fun r hr hin => by
    have hrw : NoWrap r.1 r.2 := (h.regions.1 r (List.mem_append_left _ hr)).1.1
    exact ProverAsm.Bus.X64.Balance.not_inRange_of_apart (apart_flip (hpre r hr)) hrw hnw
      (ProverAsm.Transcript.X64Tier.inRange_add _ hi) hin
  refine byte_kept h.toBalanceEntry hS hA hrs hl hd (fun ⟨r, hr, hin⟩ => ?_) (hown i hi) hns
    (not_out_of (hown i hi) (fun ⟨r, hr, hin⟩ => hnr r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)) hin) hns
      (hmap i hi)) (hmap i hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hnr _ List.mem_cons_self hin
    · exact hnr _ (List.mem_cons_of_mem _ List.mem_cons_self) hin

/-- **A leaf that writes only the frame keeps the bytes off the entry's stack.** -/
theorem leaf_keepS (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own))
    {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A entryB g L) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy (limOf Sy) = true)
    (hl : LimOk A entryB (limOf Sy) = true) (hfo : (limOf Sy).all (·.1 == 0) = true) {q : BitVec 64}
    (hq : ¬scratchRet m0 S q) : st'.data.dmem.get? q = st.data.dmem.get? q :=
  hm.sameOutside_within hA.wf hw q fun ⟨r, hr, hrest⟩ => by
    have hr0 : r.1 = 0 := by simpa using List.all_eq_true.mp hfo r hr
    have hrl := List.all_eq_true.mp hl r hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hrl
    have h2416 : r.2.2 ≤ 2416 := by
      rcases hrl.1 with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · simp [hr0] at h
    exact hq (frame_write h hS hreg hr0 h2416 ⟨r, List.mem_singleton_self _, hrest⟩)

/-- **A block is off the entry's stack.** -/
theorem blk_offStack (h : BalanceInputs rt S σ0 a m0) {σ : RtState} {d : MachineData} {L : List (BitVec 64 × Nat)}
    (hB : Blocks σ0 m0 σ d L) {x : BitVec 64 × Nat} (hx : x ∈ L) : OffStack m0 S x.1 x.2 := by
  refine ⟨(hB.2 x hx).2.1.2.1, blk_apart hB hx (Nat.succ_pos _) fun j hj => ?_⟩
  have := ProverAsm.Transcript.X64Tier.inRange_add (rspOf m0 - BitVec.ofNat 64 S) (n := S + 8) hj
  exact stack_entry h this

/-- **`push_terms`' regions** at the call: the terms' `Vec`, the weight's copy and the constant part in the frame, the
terms' buffer a block of `L`; its two tables. -/
theorem pt_regions (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d1 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {σ : RtState} {L : List (BitVec 64 × Nat)}
    (hs : StateB rt σ0 m0 a σ L d1) {x : BitVec 64 × Nat} (hx : x ∈ L) :
    RegionsRo σ d1 Sr [(rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 1400, 24),
      (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 280, 24),
      (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 2088, 24), x] pushTermsRodata := by
  have hfz : fsz = 2464 := rfl
  obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  have hto : ∀ o, o ≤ fsz → (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - fsz + o :=
    fun o ho => by rw [toNat_add_ofNat _ _ (by rw [hlf]; omega), hlf]
  have hB := hs.2.2.1
  have hoff := offStack_callee h hSr hd (blk_offStack h hB hx)
  have hfr : ∀ o, 8 ≤ o → o + 24 ≤ fsz + 8 → _ := fun o h1 h2 => frame_range h hSr hd hs.1 (n := 24) h1 h2
  have f1 := hfr 1400 (by decide) (by decide)
  have f2 := hfr 280 (by decide) (by decide)
  have f3 := hfr 2088 (by decide) (by decide)
  refine ⟨⟨fun r hr => ?_, ?_⟩, fun t ht => ?_, fun t ht r hr => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨f1.1, f1.2.1, f1.2.2.1⟩
    · exact ⟨f2.1, f2.2.1, f2.2.2.1⟩
    · exact ⟨f3.1, f3.2.1, f3.2.2.1⟩
    · exact ⟨hoff.1, fun i hi => (blk_byte hB (inBlk_of hx (hB.2 _ hx).2.1.2.1 hi)).2.1,
        hs.1.got.2.1 _ (hB.2 _ hx).2.2⟩
  · refine List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun r hr => ?_,
      List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩⟩⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl | rfl
      · unfold Apart; rw [hto _ (by decide), hto _ (by decide)]; omega
      · unfold Apart; rw [hto _ (by decide), hto _ (by decide)]; omega
      · exact apart_flip (hoff.2 (by decide) (by decide) (by decide))
    · rcases hr with rfl | rfl
      · unfold Apart; rw [hto _ (by decide), hto _ (by decide)]; omega
      · exact apart_flip (hoff.2 (by decide) (by decide) (by decide))
    · subst hr
      exact apart_flip (hoff.2 (by decide) (by decide) (by decide))
  · obtain ⟨-, h1, h2, h3, h4, -⟩ := pt_tables h t ht
    exact ⟨(offStack_callee h hSr hd h1).1, fun i hi => entry_not_own hs.1 (h4 i hi) (h2 i hi), h3⟩
  · obtain ⟨hpos, h1, h2, h3, h4, -⟩ := pt_tables h t ht
    have ho := offStack_callee h hSr hd h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ho.2 (by decide) (by decide) (by decide)
    · exact ho.2 (by decide) (by decide) (by decide)
    · exact ho.2 (by decide) (by decide) (by decide)
    · exact apart_flip (blk_apart hB hx hpos fun j hj => ⟨h4 j hj, h2 j hj⟩)

/-- **The call of `push_terms`** (1109 to 1119) for coordinate `i`. -/
theorem e1109_1119 (h : BalanceInputs rt S σ0 a m0) (hSp : Sp + 112 + fsz ≤ S) (hpt : PushTermsSpec rt Sp) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1109 s)
      (BaseE rt S σ0 m0 a [] (c1109 s) (WQB a V s (Q1109 a V m0 s i))) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk (c1109 s) (.callTo (call1109 s)) lf = true)
    (hg : hasG (c1109 s) (c1119 s) [1174, 1175, 1176, 1260, 1261, 1262] w1109vs lf = true)
    (hfo : frameOnly lf = true) (hstop : lf.stop = .call pushTermsLabel 1119) (hf1 : frameFree 1400 24 lf = true)
    (hf2 : frameFree 2088 24 lf = true) (hwc : wordsChk lf.S false wtW = true) {st1 : MachineState}
    (hl : lf.Holds ((c1109 s).envAt k g st.data) k st1) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1119 s)
      (BaseE rt S σ0 m0 a [] (c1119 s) (WQB a V s (Q1119 a V m0 s i))) g' st2 (rtRel σ0.own)) ∨ AtStop st2) st1 := by
  have hS : fsz ≤ S := by omega
  set env := (c1109 s).envAt k g st.data with henv
  have hrsA : (c1109 s).rs = rsF ++ [(1413, 24)] := rfl
  have hrsB : (c1119 s).rs = rsF ++ [] := (List.append_nil _).symm
  have hl7 : (c1119 s).rs.length = 7 := by rw [hrsB, rsF_eq]; rfl
  have h0 : (c1109 s).rs[0]? = some (17, fsz + 72) := by rw [hrsA, rsF_eq]; rfl
  have hb0 := region0 hA h0 (d := st.data)
  have hr7 : env.regions[7]? = some (g 1413, 24) := by
    show ((c1109 s).regions g)[7]? = _
    rw [Cut.regions_get, hrsA, rsF_eq]; rfl
  obtain ⟨hlim, hlow, hex, hrsp⟩ := leafOk_call_low hok
  have hw := leafOk_call_within hok
  have hall : (limOf lf.S).all (fun q => !([] : List Nat).contains q.1) = true := List.all_eq_true.mpr fun _ _ => rfl
  obtain ⟨hdf, hargs, σ, L, hst, hreg, ⟨⟨hq, hwv⟩, hβ⟩⟩ := hA.p
  have hm := hl.1
  have hs1 := StateB.leaf h hS hA hreg hst hm hw (limOkE_of hlim hall)
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hkB := leaf_keepB h hS hA hreg hs1.2.2.1 hm hw (limOkE_of hlim hall) hfo
  obtain ⟨hBF, L0, cp, rfl, hSQ, h16, hi, h31, h1413, hcp, h34, h35, hT, hT2⟩ := hq
  obtain ⟨hp, -⟩ := side915 h hs hA hSQ.1
  set fb := rspOf m0 - BitVec.ofNat 64 fsz with hfb
  set tp := g 1175 with htp
  set cap := (g 1174).toNat with hcap
  set c := (blkOf a s (g 32).toNat).coords[i] with hc
  have hfz : fsz = 2464 := rfl
  have hmem : c ∈ (blkOf a s (g 32).toNat).coords := List.getElem_mem hi
  have hSr : Sp + 112 * (toLC c).height + fsz ≤ S := by have := coord_height hBF.1 hmem; omega
  -- the arguments
  have hbase0 : env.base 0 = fb := Env.base_eq hb0
  have hptr : ∀ {r : Reg64} {o : Nat}, (r, Sym.ptr 0 (o : Int)) ∈ argsPT → reg st1.data r = fb + BitVec.ofNat 64 o :=
    fun {r o} hr => by
      rw [show reg st1.data r = _ from hm.regs r _ (leafOk_call_arg hok hr)]
      show env.base 0 + BitVec.ofInt 64 o = _
      rw [hbase0, BitVec.ofInt_natCast]
  have hrdi : reg st1.data .rdi = g 34 :=
    hm.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .var 34) (by simp [call1109, argsPT]))
  have hrdx : reg st1.data .rdx = g 25 :=
    hm.regs .rdx _ (leafOk_call_arg hok (r := .rdx) (v := .var 25) (by simp [call1109, argsPT]))
  have hrsi : reg st1.data .rsi = fb + BitVec.ofNat 64 280 := hptr (r := .rsi) (o := 280) (by simp [argsPT])
  have hrcx : reg st1.data .rcx = fb + BitVec.ofNat 64 1400 := hptr (r := .rcx) (o := 1400) (by simp [argsPT])
  have hr8 : reg st1.data .r8 = fb + BitVec.ofNat 64 2088 := hptr (r := .r8) (o := 2088) (by simp [argsPT])
  have hcols := h.inputsAt.2.2.2.2.2.2.1
  have hn3 := h.inputsAt.2.2.2.2.2.2.2.1
  have hnwc := hcols.1
  unfold NoWrap at hnwc
  have hlen : (g 25).toNat = a.cols.length := by
    rw [args_ofNat h hargs (k := 2) (by decide), BitVec.toNat_ofNat, hn3, Nat.mod_eq_of_lt (by omega)]
  have hxB : ((tp, 48 * cap) : BitVec 64 × Nat) ∈ (tp, 48 * cap) :: L0 := List.mem_cons_self
  obtain ⟨hpos, ⟨-, hnwt, -⟩, hlive1⟩ := hs1.2.2.1.2 _ hxB
  dsimp only at hpos
  have hnwL : ∀ x ∈ (tp, 48 * cap) :: L0, NoWrap x.1 x.2 := fun x hx => (hs1.2.2.1.2 x hx).2.1.2.1
  have hT1 := hT.keep hnwL hkB
  obtain ⟨t1, t2, t3, t4, t5, -, t7⟩ := hT1
  have hcU : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 1400) cap :=
    LayoutTables.known_usize hA hm (r := 0) (o := 1400) (v := .var 1174) (by simp [c1109, frameW]) hb0 (by decide)
      fun t ht => by simpa using List.all_eq_true.mp hf1 t (List.mem_range.mpr (by omega))
  have hpU : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 1408) tp.toNat :=
    LayoutTables.known_usize hA hm (r := 0) (o := 1408) (v := .var 1175) (by simp [c1109, frameW]) hb0 (by decide)
      fun t ht => by
        have := List.all_eq_true.mp hf1 (8 + t) (List.mem_range.mpr (by omega))
        rw [← Nat.add_assoc] at this
        simpa using this
  have hnU : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 1416) (g 1176).toNat :=
    LayoutTables.known_usize hA hm (r := 0) (o := 1416) (v := .var 1176) (by simp [c1109, frameW]) hb0 (by decide)
      fun t ht => by
        have := List.all_eq_true.mp hf1 (16 + t) (List.mem_range.mpr (by omega))
        rw [← Nat.add_assoc] at this
        simpa using this
  have hinj : ∀ o j, off (fb + BitVec.ofNat 64 o) j = fb + BitVec.ofNat 64 (o + j) := fun o j => by
    rw [off, add_lit_add]
  have hcA : ∀ d, InputsKept a m0 d → TCoordAt d (g 34) (toLC c) := fun d hd => by
    rw [h34]
    exact coordAt_toLC _ (coordsAt_get (hcp d hd).2.2 i hi)
  have hkS : ∀ q, ¬scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    leaf_keepS h hS hA (by simpa using hreg) hm hw (limOk_of hlim) hfo hq
  have hdirty : ∀ q ∈ (c1109 s).dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ (c1109 s).born ∧ ∃ j n, (c1109 s).rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n) := fun q hq => by
    simp only [c1109, dirtyF, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨rfl, by decide⟩
    · exact .inr (.inl ⟨rfl, le_refl _⟩)
  have htab : ∀ t ∈ pushTermsRodata, ∀ i < t.2,
      st1.data.dmem.get? (t.1 + BitVec.ofNat 64 i) = m0.dmem.get? (t.1 + BitVec.ofNat 64 i) := fun t ht i hi => by
    obtain ⟨-, ⟨hnw, hap⟩, -⟩ := pt_tables h t ht
    obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
    exact (hkS _ (not_scratchRet hS0 hS1 hnw hap hi)).trans (pt_kept h hS hA hrsA rfl hdirty ht hi)
  have hregs := pt_regions h hSr hrsp1 hs1 hxB
  have f1 := frame_range h hSr hrsp1 hs1.1 (o := 1400) (n := 24) (by decide) (by decide)
  have f3 := frame_range h hSr hrsp1 hs1.1 (o := 2088) (n := 24) (by decide) (by decide)
  have hpre : PushTermsPre rt Sp σ (toLC c) (wtOf a s i) a.cols.length (termsAt a s (g 32).toNat i).1
      (termsAt a s (g 32).toNat i).2 tp cap a.inputs st1.data := by
    refine ⟨hm.df.trans hdf, callee_rtPre h.toBalanceEntry hSr hrsp1 hs1.2.1 hs1.1, ?_, ?_, fun d hd => ?_, ?_, ?_,
      publics_lt h hBF.1 hmem, ⟨⟨cap, ?_, ?_, ?_, t2, by omega, t4, t5⟩, t7⟩, ?_, .inr hlive1, ?_, ⟨fun j hj => ?_, ?_⟩,
      ⟨fun j hj => ?_, h.jumpTable.2.1, fun j hj => ?_⟩, ?_, fun q hq => ?_⟩
    · rw [hrdi]; exact hcA _ hs1.2.2.2.1
    · have := (hcp _ hs1.2.2.2.1).2.1
      rw [hrdi, h34]
      unfold NoWrap at this ⊢
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hrdi]
      exact hcA d fun q hq => (hd q hq).trans (hs1.2.2.2.1 q hq)
    · -- the weight's copy
      rw [hrsi]
      have hwt := (hwv.1 s hs).1 i (by omega)
      have hwt' : BytesAt st.data.dmem (g 1413) (wtOf a s i).toBytes := by
        rw [h1413, hBF.2.2.2.1]; exact hwt
      have h24 : (wtOf a s i).toBytes.length = 24 := LayoutTables.E_toBytes_length _
      intro j hj
      rw [h24] at hj
      have hwm : (⟨0, 280 + 8 * (j / 8), 8, .load 7 (8 * (j / 8)) 8⟩ : Write) ∈ wtW := by
        rcases (by omega : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2) with h | h | h <;> rw [h] <;> simp [wtW]
      have e := word_after hm hwc hwm hb0 (by dsimp only; omega) (by intro hf; cases hf) (j % 8)
        (Nat.mod_lt _ (by decide))
      dsimp only at e
      rw [show 280 + 8 * (j / 8) + j % 8 = 280 + j by omega] at e
      rw [add_lit_add, e]
      show some (byteOf (env.load 7 (8 * (j / 8)) 8) (j % 8)) = _
      rw [byteOf_load (Nat.mod_lt _ (by decide)) (by decide), show 8 * (j / 8) + j % 8 = j by omega,
        Env.base_eq hr7]
      show some ((st.data.dmem.get? (g 1413 + BitVec.ofNat 64 j)).getD 0) = _
      rw [hwt' j (by rw [h24]; exact hj)]
      rfl
    · rw [hrdx]; exact hlen
    · rw [hrcx]; exact hcU
    · rw [hrcx, hinj]; exact hpU
    · rw [hrcx, hinj, ← t1]; exact hnU
    · rw [hrcx]; exact hcU
    · -- the constant part
      rw [hr8]
      refine bytesAt_of_limbsAt hT2 fun kk hk t ht => ?_
      rw [add_lit_add, ← Nat.add_assoc]
      have hwm : (⟨0, 2088 + 8 * kk, 8, .var (1260 + kk)⟩ : Write) ∈ (c1109 s).words := by
        rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl <;> simp [c1109, frameW]
      exact LayoutTables.known_byte hA hm hwm hb0 (by dsimp only; omega) (fun t ht => by
        have := List.all_eq_true.mp hf2 (8 * kk + t) (List.mem_range.mpr (by dsimp only at ht; omega))
        rw [← Nat.add_assoc] at this
        simpa using this) t ht
    · have hm1 : pushTermsTable ∈ balanceRodata := by simp [balanceRodata, pushTermsTable]
      have hl1 : pushTermsTable.2.length = 16 := by decide
      exact (htab (addrOf pushTermsTable.1, 16) (by simp [pushTermsRodata]) j (by rw [← hl1]; exact hj)).trans
        ((h.tables _ hm1).1.1 j hj)
    · exact (h.tables pushTermsTable (by simp [balanceRodata, pushTermsTable])).1.2
    · exact hk1.trans_isSome (hA.kept.getRt ((pt_tables h (jumpTableRegion pushTermsJT pushTermsArms)
        (by simp [pushTermsRodata])).2.2.1 j hj) (h.jumpTable.1 j hj))
    · obtain ⟨v, hv, he⟩ := h.jumpTable.2.2 j hj
      refine ⟨v, fun t ht => ?_, he⟩
      have ht4 : t < 4 := by simpa using ht
      rw [add_lit_add]
      refine (htab (jumpTableRegion pushTermsJT pushTermsArms) (by simp [pushTermsRodata]) (4 * j + t)
        (by show 4 * j + t < 4 * pushTermsArms.length; omega)).trans ?_
      have := hv t ht
      rw [add_lit_add] at this
      exact this
    · rw [hrcx, hrsi, hr8]; exact hregs
    · obtain ⟨hmq, hnq, hsq⟩ := input_byte h hq
      refine ⟨entry_not_own hs1.1 hmq hnq, fun hc => hsq (callee_stack h.toBalanceEntry hSr hrsp1 hc).1, fun hc => ?_,
        fun hc => ?_, fun hc => not_src hmq hnq (blk_byte hs1.2.2.1 (inBlk_of_range hxB hnwt hc)).1⟩
      · rw [hrcx] at hc; exact hsq (f1.2.2.2 q hc)
      · rw [hr8] at hc; exact hsq (f3.2.2.2 q hc)
  have he : callEntry env lf.stop = some (Kraken.Labels.label! pushTermsLabel) := by rw [hstop]; rfl
  refine (Balance.At2.callStep hA hok hl he (hpt σ (toLC c) (wtOf a s i) a.cols.length _ _ tp cap a.inputs) hpre
    (Rc := fun q => σ.own q ∨ scratch st1.data (Sp + 112 * (toLC c).height) q ∨ InRange tp (48 * cap) q ∨
      (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := BaseB rt S σ0 m0 a (c1119 s) (WQB a V s (Q1119 a V m0 s i))) (fun _ _ h => .inl h)
    fun st2 hq2 => ?_).mono fun _ h => h.imp (fun h => ⟨_, At2.baseE h⟩) id
  obtain ⟨σ', tp', cap', hpost, hdf2, hliveK, hliveN, hno, hT', hcU', hcle, hcl, hown, hconst⟩ := hq2
  rw [hrcx, hr8] at hpost hno
  rw [hrcx] at hT' hcU'
  rw [hr8] at hconst
  have hnl := hcl.resolve_left (by omega)
  have hosrc : ∀ q, InRange tp (48 * cap) q → σ0.own q ∨ Unm m0 q := fun q hq =>
    (blk_byte hs1.2.2.1 (inBlk_of_range hxB hnwt hq)).1
  have hapO := (List.pairwise_cons.mp hs1.2.2.1.1).1
  obtain ⟨hs2, hkeep⟩ := StateB.swap (new := (tp', 48 * cap')) h hSr hrsp1 hs1 hpost
    (fun q hq => by
      rcases hq with hq | hq | hq
      · exact .inl (f1.2.2.2 q hq)
      · exact .inl (f3.2.2.2 q hq)
      · exact .inr hq)
    (fun q hq ho => by
      rcases hq with hq | hq | hq
      · exact absurd ho (hno q ⟨_, List.mem_cons_self, hq⟩)
      · exact absurd ho (hno q ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩)
      · exact hq)
    hliveK hliveN
    (by dsimp only; omega) hnl fun j hj => by
      dsimp only at hj ⊢
      rcases hown with he | h0 | ⟨n, hn, hH, -⟩
      · rw [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .inr (.inr (ProverAsm.Transcript.X64Tier.inRange_add _ hj))
      · omega
      · exact (hH.2.2 j (by omega)).1
  set g' := (call1109 s).ghosts (c1109 s) lf.S env st2.data with hg'
  have hv : ∀ j v, (j, v) ∈ w1109vs → j ∉ [1174, 1175, 1176, 1260, 1261, 1262] → g' j = v.eval env :=
    fun j v hj hne => gC_hasGM hg (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
      simp only [call1109, List.find?_cons, List.find?_nil, beq_false_of_ne (Ne.symm hne.1),
        beq_false_of_ne (Ne.symm hne.2.1), beq_false_of_ne (Ne.symm hne.2.2.1), beq_false_of_ne (Ne.symm hne.2.2.2.1),
        beq_false_of_ne (Ne.symm hne.2.2.2.2.1), beq_false_of_ne (Ne.symm hne.2.2.2.2.2)]) _ _ hj
  have hlo : ∀ j < 31, g' j = g j := fun j hj => gC_low hlow hex _ _ hj
  have hk : ∀ j ∈ Balance.keepS, g' j = g j := fun j hj => hv j (.var j) (by
    simp only [w1109vs, List.mem_append, keepSV_mem j hj, or_true]) (by revert j; decide)
  have hkB' : ∀ j ∈ keepB, g' j = g j := fun j hj => hv j (.var j) (by
    have := List.mem_map_of_mem (f := fun j => (j, Sym.var j)) hj
    simp only [w1109vs, keepBV, List.mem_append, this, true_or, or_true]) (by revert j; decide)
  have hkm := keepS_mem hs
  have hmr : ∀ {o j : Nat}, ((call1109 s).resM.find? fun q => q.2.2 == j) = some (0, o, j) →
      g' j = word st2.data.dmem (fb + BitVec.ofNat 64 o) := fun {o j} hj => by
    show gC _ (call1109 s).res (call1109 s).resM _ _ j = _
    unfold gC
    rw [show (call1109 s).res = [] from rfl, List.find?_nil, hj]
    dsimp only
    rw [hbase0]
  obtain ⟨⟨cap2, u1, u2, u3, u4, u5, u6, u7⟩, hTs⟩ := hT'
  have e1174 : g' 1174 = BitVec.ofNat 64 cap' := by
    rw [hmr (o := 1400) (by rfl)]; exact LayoutTables.word_of_usizeAt hcU'
  have ecap : (g' 1174).toNat = cap' := by rw [e1174, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcU'.1]
  have ecap2 : cap2 = cap' := by
    have := congrArg BitVec.toNat ((LayoutTables.word_of_usizeAt u1).symm.trans (LayoutTables.word_of_usizeAt hcU'))
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt u1.1, Nat.mod_eq_of_lt hcU'.1] at this
  have e1175 : g' 1175 = tp' := by
    rw [hinj] at u2
    rw [hmr (o := 1408) (by rfl), LayoutTables.word_of_usizeAt u2]
    exact ofNat_toNat64 _
  have e1176 : (g' 1176).toNat = (termsAt a s (g 32).toNat (i + 1)).1.size := by
    rw [hinj] at u3
    rw [hmr (o := 1416) (by rfl), LayoutTables.word_of_usizeAt u3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt u3.1,
      termsAt_succ a s _ hi]
  have e32 : g' 32 = g 32 := hv 32 (.var 32) (by simp [w1109vs]) (by decide)
  have h63 := (hpost.2.2.1.2.2 _ hnl).2.2.2.1
  dsimp only at h63
  have hwv2 : WV a V g' st2.data.dmem := hwv.keepL (Blocks.tail hs1.2.2.1) hSQ.wts
    (fun j hj => hk _ (keepA_sub _ (keepA_wv _ hj)))
    fun q hq => (hkeep q hq).trans (hkB q (hq.of_append_right (L1 := [_])))
  have hregB : RegOk σ0 S m0 (c1119 s) entryB g' ((tp', 48 * cap') :: L0) :=
    regOkB_of h hA hrsA rfl hlo hrsB fun r b n h7 hb => (no_new hl7 h7 hb).elim
  have h0B : ((c1119 s).envAt k g' st2.data).regions[0]? = some (fb, fsz + 72) := by
    show ((c1119 s).regions _)[0]? = _
    rw [Cut.regions_get, hrsB, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hlo 17 (by decide), base17 hA]
  obtain ⟨-, -, hW, -⟩ := hSQ.1.2 s hs
  have hcall := rt_call_eff_mix (B := c1119 s) (g' := g') (p := 7) h hSr hA h0 hrsp1 hk1 hs1.1
    (hpost.give fun _ => False) (Gx := InRange tp (48 * cap)) (clim := [(0, 1400, 1424), (0, 2088, 2112)])
    (fun q hq => by
      obtain ⟨hS0, hS1⟩ := stack_facts h.toBalanceEntry
      have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
      have hto : ∀ o, o ≤ fsz → (fb + BitVec.ofNat 64 o).toNat = fb.toNat + o := fun o ho =>
        toNat_add_ofNat _ _ (by rw [hfb, hlf]; omega)
      rcases hq with hq | hq | hq
      · rw [inRange_iff f1.1.1, hto _ (by decide)] at hq
        exact .inl ⟨(0, 1400, 1424), List.mem_cons_self, fb, fsz + 72, hb0, hq.1, by dsimp only; omega⟩
      · rw [inRange_iff f3.1.1, hto _ (by decide)] at hq
        exact .inl ⟨(0, 2088, 2112), List.mem_cons_of_mem _ List.mem_cons_self, fb, fsz + 72, hb0, hq.1,
          by dsimp only; omega⟩
      · exact .inr hq)
    hosrc (fun _ h => h.elim)
    (fun r b n hr j hj hc => by
      rcases Nat.lt_or_ge r 7 with h7 | h7
      · have := old_byte h hS (by simpa using hreg) (.inl h7) hr j hj
        exact not_src this.1 this.2 (hosrc _ hc)
      · have hrA : ((c1109 s).regions g)[r]? = some (b, n) := hr
        obtain rfl := only7 (B := c1109 s) (by rw [hrsA, rsF_eq]; rfl) h7 hrA
        rw [show ((c1109 s).regions g)[7]? = some (g 1413, 24) from hr7, Option.some.injEq, Prod.mk.injEq] at hrA
        obtain ⟨rfl, rfl⟩ := hrA
        have hnw3 := hnwL _ (List.mem_cons_of_mem _ hW)
        have hap := hapO _ hW
        unfold NoWrap at hnw3
        unfold Apart at hap
        dsimp only at hnw3 hap
        rw [inRange_iff hnwt, h1413, hBF.2.2.2.1, add_lit_add, toNat_add_ofNat _ _ (by omega)] at hc
        omega)
    (fun r b n hr j hj => RegOk.bytes h hS (by simpa using hreg) hs1.1 hs1.2.2.1 hr hj)
  refine ⟨hcall, fun q hq => absurd hq List.not_mem_nil,
    freshB h hS hregB hs2.2.2.1 (fun q hq => by
        have hpc : (c1119 s).rs.all (0 < ·.2) = true := by rw [hrsB, rsF_eq]; decide
        simpa using List.all_eq_true.mp hpc q hq)
      (fun r h7 hr => absurd hr (by show ¬r < (c1119 s).rs.length; omega))
      (fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hl7 h7 hb).elim),
    fun q hq => absurd (show q ∈ ([] : List (Sym × Nat × Int)) from hq) List.not_mem_nil, alignL_ok h hS h0B, hdf2,
    fun j hj => (hlo _ (by omega)).trans (hargs j hj), σ', (tp', 48 * cap') :: L0, hs2, hregB,
    ⟨⟨hBF.keep e32 (hv 33 (.var 33) (by simp [w1109vs]) (by decide)) hkB' (hk _ hkm.1) (hk _ hkm.2.2.2.1)
      (hk _ hkm.2.2.1), L0, cp, by rw [e1175, ecap], hSQ.keep hk hlo, by rw [e32]; exact h16, by rw [e32]; exact hi,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hwv2⟩,
    LimbsAt.of3 hβ (hkB' 1142 (by decide)) (hkB' 1143 (by decide)) (hkB' 1144 (by decide))⟩
  · rw [hv 31 (.var 31) (by simp [w1109vs]) (by decide)]; exact h31
  · rw [hv 34 (.ptr 7 0) (by simp [w1109vs]) (by decide), hkB' 1013 (by decide)]
    show env.base 7 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr7, BitVec.ofInt_ofNat, BitVec.add_zero, h1413]
  · rw [hkB' 1004 (by decide), e32]; exact hcp
  · rw [hv 35 (.var 34) (by simp [w1109vs]) (by decide)]; exact h34
  · rw [hv 36 (.var 35) (by simp [w1109vs]) (by decide), e32]; exact h35
  · rw [e32, ecap, e1175, e1176]
    refine ⟨rfl, ?_, h63, u6, u7, .inr List.mem_cons_self, ?_⟩
    · rw [termsAt_succ a s _ hi, ← ecap2]; exact u4
    · rw [termsAt_succ a s _ hi]; exact hTs
  · rw [e32, termsAt_succ a s _ hi]
    refine limbsAt_of_bytesAt hconst fun kk hk => ?_
    rw [add_lit_add]
    rcases (by omega : kk = 0 ∨ kk = 1 ∨ kk = 2) with rfl | rfl | rfl
    · exact hmr (o := 2088) (by rfl)
    · exact hmr (o := 2096) (by rfl)
    · exact hmr (o := 2104) (by rfl)

/-- **`push_terms`' call**: after the return, or a stop. -/
theorem step_c1109 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSp : Sp + 112 + fsz ≤ S)
    (hpt : PushTermsSpec rt Sp) {s : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1109 s)
      (BaseE rt S σ0 m0 a [] (c1109 s) (WQB a V s (Q1109 a V m0 s i))) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1119 s)
        (BaseE rt S σ0 m0 a [] (c1119 s) (WQB a V s (Q1119 a V m0 s i))) g' st' (rtRel σ0.own)) st := by
  obtain ⟨l1, hrun, hw, hc⟩ := walk1109 s hs
  simp only [walkB, leavesOk, w1109chk, List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and,
    List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hw hc
  obtain ⟨⟨⟨⟨⟨g1, f1⟩, s1⟩, r1⟩, r2⟩, w1⟩ := hc
  exact At2.walk hp hA hrun ⟨ret_call hw rfl _ _, trivial⟩
    ⟨fun st1 hl => (e1109_1119 h hSp hpt hs hA hw g1 f1 (beq_iff_eq.mp s1) r1 r2 w1 hl).mono fun _ h => h.symm, trivial⟩

/-- **The coordinates' loop**: from its head (1105) past `i` coordinates, to the block's push (1138), its terms' block
among those of the `LeafBlock`s, or a stop. -/
theorem coords_run (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSp : Sp + 112 + fsz ≤ S)
    (hpt : PushTermsSpec rt Sp) {s : Nat} (hs : s < 3) : ∀ (n i : Nat) (g : Nat → BitVec 64) (st : MachineState),
      16 ≤ i + n →
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1105 s)
        (BaseE rt S σ0 m0 a [] (c1105 s) (WQB a V s (Q1105 a V m0 s i))) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ X g',
        At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (c1138 s)
          (BaseE rt S σ0 m0 a [8] (c1138 s) (WQB a ⟨V.p, V.lbs, X⟩ s (Q1138 a ⟨V.p, V.lbs, X⟩ s))) g' st'
            (rtRel σ0.own)) st := by
  have hS : fsz ≤ S := by omega
  intro n
  induction n with
  | zero =>
    intro i g st hn hA
    obtain ⟨-, -, σ, L, -, -, ⟨⟨hq, -⟩, -⟩⟩ := hA.p
    obtain ⟨hBF, L0, cp, -, -, -, -, hi, -⟩ := hq
    have := coords_le16 h s _ (blkOf_mem hBF.1)
    omega
  | succ n ih =>
    intro i g st hn hA
    refine (step_c1105 hp h hS hs (coords_le16 h s) hA).bind fun st1 ⟨g1, hA1⟩ => ?_
    refine (step_c1109 hp h hSp hpt hs hA1).bind fun st2 h2 => ?_
    rcases h2 with h2 | ⟨g2, hA2⟩
    · exact .done _ (.inl h2)
    refine (step_c1119 hp h hS hs hA2).bind fun st3 h3 => ?_
    rcases h3 with ⟨g3, hA3⟩ | ⟨g3, hA3⟩
    · exact ih (i + 1) g3 st3 (by omega) hA3
    · exact .done _ (.inr ⟨_, g3, hA3⟩)

end

end

end ProverAsm.Bus.X64.Balance.Steps
